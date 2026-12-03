# TP3 INF8775 - Gerrymandering
# GUINDON Theo (2255253), BAKKALI Rayane (2557192), KHAN CHANGAZI Anusha (2155059)

import math
import random
import time


def gerrymandering(matrix, time_limit=150.0, max_iters=None, seed=None):
    t_debut = time.time()
    rand = random.Random(seed)

    n = len(matrix)
    if n == 1:
        return [[(0, 0)]]

    nb_villes = n * n
    dist_max = math.ceil(n / 2)
    seuil = 500

    # on met tout en listes 1D pour pas passer notre temps avec des (i, j)
    votes_liste = []
    liste_u = []
    liste_v = []
    for i in range(n):
        for j in range(n):
            votes_liste.append(matrix[i][j])
            # truc avec u = i+j et v = i-j pour la distance manhattan
            liste_u.append(i + j)
            liste_v.append(i - j)

    # etape 1 : solution de depart en serpentin par bandes pour etre deja compact
    def faire_serpentin(hauteur):
        ordre = []
        nb_bandes = math.ceil(n / hauteur)
        for b in range(nb_bandes):
            debut_l = b * hauteur
            fin_l = min(n, (b + 1) * hauteur)
            lignes = list(range(debut_l, fin_l))

            if b % 2 == 0:
                cols = list(range(n))
            else:
                cols = list(range(n - 1, -1, -1))

            for idx_c in range(len(cols)):
                j = cols[idx_c]
                if idx_c % 2 == 0:
                    lignes_parcours = lignes
                else:
                    lignes_parcours = list(reversed(lignes))
                for i in lignes_parcours:
                    ordre.append(i * n + j)

        res = []
        for d in range(n):
            res.append(ordre[d * n:(d + 1) * n])
        return res

    def calc_pen_distance(liste_groupes):
        total = 0
        for g in liste_groupes:
            us = []
            vs = []
            for k in g:
                us.append(liste_u[k])
                vs.append(liste_v[k])
            # si ca rentre deja dans la boite, pas besoin de tester toutes les paires
            if max(us) - min(us) <= dist_max and max(vs) - min(vs) <= dist_max:
                continue

            for a in range(len(g)):
                ua = liste_u[g[a]]
                va = liste_v[g[a]]
                for b in range(a + 1, len(g)):
                    du = abs(ua - liste_u[g[b]])
                    dv = abs(va - liste_v[g[b]])
                    depasse = max(du, dv) - dist_max
                    if depasse > 0:
                        total += depasse * depasse
        return total

    # on teste des hauteurs proches de sqrt(n) en premier, ca donne presque des carres
    meilleure_init = None
    meilleure_pen_init = None
    hauteurs = list(range(1, n + 1))
    hauteurs.sort(key=lambda h: abs(h - math.sqrt(n)))
    for h in hauteurs:
        cand = faire_serpentin(h)
        p = calc_pen_distance(cand)
        if meilleure_init is None or p < meilleure_pen_init:
            meilleure_pen_init = p
            meilleure_init = cand
        if p == 0:
            break

    groupes = []
    for g in meilleure_init:
        groupes.append(list(g))

    # etape 2 : tableaux pour le recuit simule
    circ_de_ville = [0] * nb_villes
    pos_dans_circ = [0] * nb_villes
    sommes_circ = [0] * n
    tailles_circ = [0] * n

    for d in range(n):
        g = groupes[d]
        tailles_circ[d] = len(g)
        s = 0
        for idx in range(len(g)):
            k = g[idx]
            circ_de_ville[k] = d
            pos_dans_circ[k] = idx
            s += votes_liste[k]
        sommes_circ[d] = s

    nb_perdues = 0
    pen_taille = 0
    for d in range(n):
        if sommes_circ[d] <= seuil * tailles_circ[d]:
            nb_perdues += 1
        diff_t = tailles_circ[d] - n
        pen_taille += diff_t * diff_t
    pen_dist = calc_pen_distance(groupes)

    # bonus concave pour pousser l'algo a grouper les mauvaises villes ensemble
    poids_forme = 0.2 * n

    def calc_forme(somme_v, taille_c):
        manque = seuil * taille_c - somme_v
        if manque >= 0:
            return math.sqrt(manque + 1)
        return 0.0

    bonus_forme = 0.0
    for d in range(n):
        bonus_forme += calc_forme(sommes_circ[d], tailles_circ[d])

    # compteurs de u et v par circonscription pour eviter de boucler sur n villes a chaque coup
    decalage = n - 1
    compteur_u = [[0] * (2 * n) for _ in range(n)]
    compteur_v = [[0] * (2 * n) for _ in range(n)]
    u_min = [0] * n
    u_max = [0] * n
    v_min = [0] * n
    v_max = [0] * n

    for d in range(n):
        g = groupes[d]
        for k in g:
            compteur_u[d][liste_u[k]] += 1
            compteur_v[d][liste_v[k] + decalage] += 1
        u_min[d] = min(liste_u[k] for k in g)
        u_max[d] = max(liste_u[k] for k in g)
        v_min[d] = min(liste_v[k] for k in g) + decalage
        v_max[d] = max(liste_v[k] for k in g) + decalage

    def calc_contrib(k, d, ignorer=-1):
        uk = liste_u[k]
        vk = liste_v[k]
        # test rapide : si la ville reste dans la boite permise ca ajoute 0 penalite
        if u_max[d] - dist_max <= uk <= u_min[d] + dist_max and v_max[d] - dist_max <= vk + decalage <= v_min[d] + dist_max:
            return 0

        tot = 0
        for x in groupes[d]:
            if x == ignorer:
                continue
            du = abs(uk - liste_u[x])
            dv = abs(vk - liste_v[x])
            depasse = max(du, dv) - dist_max
            if depasse > 0:
                tot += depasse * depasse
        return tot

    def enlever_ville(k):
        d = circ_de_ville[k]
        g = groupes[d]
        idx = pos_dans_circ[k]
        dernier = g[-1]
        # on met le dernier a la place pour pouvoir pop a la fin en O(1)
        g[idx] = dernier
        pos_dans_circ[dernier] = idx
        g.pop()

        u = liste_u[k]
        v = liste_v[k] + decalage
        compteur_u[d][u] -= 1
        compteur_v[d][v] -= 1
        if len(g) > 0:
            cu = compteur_u[d]
            while cu[u_min[d]] == 0:
                u_min[d] += 1
            while cu[u_max[d]] == 0:
                u_max[d] -= 1
            cv = compteur_v[d]
            while cv[v_min[d]] == 0:
                v_min[d] += 1
            while cv[v_max[d]] == 0:
                v_max[d] -= 1

    def ajouter_ville(k, d):
        circ_de_ville[k] = d
        pos_dans_circ[k] = len(groupes[d])
        groupes[d].append(k)

        u = liste_u[k]
        v = liste_v[k] + decalage
        compteur_u[d][u] += 1
        compteur_v[d][v] += 1
        if len(groupes[d]) == 1:
            u_min[d] = u
            u_max[d] = u
            v_min[d] = v
            v_max[d] = v
        else:
            if u < u_min[d]:
                u_min[d] = u
            if u > u_max[d]:
                u_max[d] = u
            if v < v_min[d]:
                v_min[d] = v
            if v > v_max[d]:
                v_max[d] = v

    score = 5 * nb_perdues * nb_perdues + pen_taille + pen_dist / n
    meilleur_score = score
    meilleure_circ = circ_de_ville[:]

    # voisins dans un rayon manhattan de 3
    rayon = 3
    voisins = []
    for di in range(-rayon, rayon + 1):
        for dj in range(-rayon, rayon + 1):
            dist = abs(di) + abs(dj)
            if dist > 0 and dist <= rayon:
                voisins.append((di, dj))

    temp_debut = 3.0
    temp_fin = 0.05
    it = 0
    prog = 0.0
    temp = temp_debut
    lam = poids_forme

    # boucle principale du recuit
    while True:
        it += 1
        if it % 256 == 0:
            ecoule = time.time() - t_debut
            prog = ecoule / time_limit
            if max_iters is not None:
                if it / max_iters > prog:
                    prog = it / max_iters
            if prog >= 1.0:
                break
            temp = temp_debut * (temp_fin / temp_debut) ** prog
            # a la fin (dernier 25%) on enleve le bonus de forme pour nettoyer taille et distance
            lam = poids_forme * max(0.0, 1.0 - prog / 0.75)
        elif max_iters is not None and it >= max_iters:
            break

        k1 = rand.randrange(nb_villes)
        di, dj = voisins[rand.randrange(len(voisins))]
        i2 = k1 // n + di
        j2 = k1 % n + dj
        if i2 < 0 or i2 >= n or j2 < 0 or j2 >= n:
            continue
        k2 = i2 * n + j2

        c1 = circ_de_ville[k1]
        c2 = circ_de_ville[k2]
        if c1 == c2:
            continue

        # 85% du temps on echange les deux villes, sinon on en deplace juste une
        faire_swap = rand.random() < 0.85

        if faire_swap:
            nouv_s1 = sommes_circ[c1] - votes_liste[k1] + votes_liste[k2]
            nouv_s2 = sommes_circ[c2] - votes_liste[k2] + votes_liste[k1]
            nouv_t1 = tailles_circ[c1]
            nouv_t2 = tailles_circ[c2]
            diff_dist = -calc_contrib(k1, c1, k1) + calc_contrib(k1, c2, k2) - calc_contrib(k2, c2, k2) + calc_contrib(k2, c1, k1)
        else:
            if tailles_circ[c1] <= 1:
                continue
            nouv_s1 = sommes_circ[c1] - votes_liste[k1]
            nouv_s2 = sommes_circ[c2] + votes_liste[k1]
            nouv_t1 = tailles_circ[c1] - 1
            nouv_t2 = tailles_circ[c2] + 1
            diff_dist = -calc_contrib(k1, c1, k1) + calc_contrib(k1, c2)

        avant_perdues = 0
        if sommes_circ[c1] <= seuil * tailles_circ[c1]:
            avant_perdues += 1
        if sommes_circ[c2] <= seuil * tailles_circ[c2]:
            avant_perdues += 1

        apres_perdues = 0
        if nouv_s1 <= seuil * nouv_t1:
            apres_perdues += 1
        if nouv_s2 <= seuil * nouv_t2:
            apres_perdues += 1

        nouv_perdues = nb_perdues - avant_perdues + apres_perdues
        nouv_pen_taille = pen_taille - (tailles_circ[c1] - n) ** 2 - (tailles_circ[c2] - n) ** 2 + (nouv_t1 - n) ** 2 + (nouv_t2 - n) ** 2
        nouv_pen_dist = pen_dist + diff_dist
        nouv_forme = bonus_forme - calc_forme(sommes_circ[c1], tailles_circ[c1]) - calc_forme(sommes_circ[c2], tailles_circ[c2]) + calc_forme(nouv_s1, nouv_t1) + calc_forme(nouv_s2, nouv_t2)

        nouv_score = 5 * nouv_perdues * nouv_perdues + nouv_pen_taille + nouv_pen_dist / n
        delta = (nouv_score - score) + lam * (nouv_forme - bonus_forme)

        if delta <= 0 or rand.random() < math.exp(-delta / temp):
            if faire_swap:
                enlever_ville(k1)
                enlever_ville(k2)
                ajouter_ville(k1, c2)
                ajouter_ville(k2, c1)
            else:
                enlever_ville(k1)
                ajouter_ville(k1, c2)

            sommes_circ[c1] = nouv_s1
            sommes_circ[c2] = nouv_s2
            tailles_circ[c1] = nouv_t1
            tailles_circ[c2] = nouv_t2
            nb_perdues = nouv_perdues
            pen_taille = nouv_pen_taille
            pen_dist = nouv_pen_dist
            bonus_forme = nouv_forme
            score = nouv_score

            if score < meilleur_score - 1e-9:
                meilleur_score = score
                meilleure_circ = circ_de_ville[:]
                if meilleur_score == 0:
                    break

    # on garde les stats pour le notebook
    gerrymandering.stats = {
        "iterations": it,
        "best_score": meilleur_score,
        "temps": time.time() - t_debut
    }

    # reconstruction des listes de tuples (i, j)
    solution = [[] for _ in range(n)]
    for k in range(nb_villes):
        solution[meilleure_circ[k]].append((k // n, k % n))
    return solution
