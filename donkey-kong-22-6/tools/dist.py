#!/usr/bin/env python3
"""Least distances from the rows and edges that `explore` wrote (untrusted: the Lean kernel checks the numbers afterwards).
dist.py rows.txt out.txt"""
import sys, heapq
INF = 20000
rows, edges, own = [], [], []
for l in open(sys.argv[1]):
    p = l.split()
    if p[0] == 'N': rows.append((int(p[2]), int(p[3])))
    elif p[0] == 'L': own.append(int(p[2]))
    else: edges.append((int(p[1]), int(p[2]), int(p[3]), [tuple(map(int, e.split('@'))) for e in p[4:]]))
n = len(rows)
# frames that a row in the air still needs, along other rows in the air if it ends there
air = [[] for _ in range(n)]
for a, b, k, ev in edges:
    if rows[a][0] == 2 and rows[b][0] == 2: air[a].append((b, k))
sys.setrecursionlimit(100000); need = {}
def rem(a):
    if a not in need: need[a] = max([own[a]] + [k + rem(b) for b, k in air[a]])
    return need[a]
for a in range(n): rem(a)
print('longest flight', max(need[a] for a in range(n) if rows[a][0] == 2))
plain = [[] for _ in range(n)]; after = [set() for _ in range(9)]; before = [set() for _ in range(9)]; pair = {}
for a, b, k, ev in edges:
    if not ev: plain[a].append((b, k)); continue
    before[ev[0][0]].add((a, ev[0][1]))
    for (e, x), (g, y) in zip(ev, ev[1:]): pair[(g, e)] = min(pair.get((g, e), INF), y - x)
    after[ev[-1][0]].add((b, k - ev[-1][1]))
W = []
for s in range(9):
    d = [INF] * n; h = [(0, 0)] if s == 8 else [(k, b) for b, k in after[s]]
    for k, b in h: d[b] = min(d[b], k)
    heapq.heapify(h)
    while h:
        k, a = heapq.heappop(h)
        if k > d[a]: continue
        for b, l in plain[a]:
            if k + l < d[b]: d[b] = k + l; heapq.heappush(h, (k + l, b))
    W.append(d)
D = [[min([INF, pair.get((e, s), INF)] + [W[s][a] + k for a, k in before[e]]) for s in range(9)] for e in range(8)]
H = {(255, 8): 0}
for S in range(255, 0, -1):
    for i in range(9):
        t = H.get((S, i))
        if t is None: continue
        for e in range(8):
            if S >> e & 1:
                key = (S & ~(1 << e), e); v = t + D[e][i]
                if v < H.get(key, INF): H[key] = v
print(n, 'rows', [sum(1 for t, _ in rows if t == i) for i in range(3)], len(edges), 'edges; events', [len(x) for x in before])
for e in range(8): print('D', e, D[e])
print('least time for all eight', min(H.get((0, i), INF) for i in range(9)))
for m in range(9): print(m, 'taken: least', min(v for (S, i), v in H.items() if 8 - bin(S).count('1') == m), end='; ')
print()
print('largest finite distance', max(x for d in W for x in d if x < INF))
with open(sys.argv[2], 'w') as f:
    print('D', sum(D[e][i] << (16 * (9 * e + i)) for e in range(8) for i in range(9)), file=f)
    print('H', *[H.get((S, i), INF) for S in range(256) for i in range(9)], file=f)
    for i, (t, c) in enumerate(rows): print('R', t, c, sum(W[s][i] << (16 * s) for s in range(9)) + ((need[i] << 144) if t == 2 else 0), file=f)
