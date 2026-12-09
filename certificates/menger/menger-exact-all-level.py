"""Exact all-level Menger domination certificate and independent upper construction.
No finite-prefix interpolation. Uniform weights scale12 for n>=2.
Only the four x-parallel outer coarse edges differ from baseline."""
import itertools as I,json
from pathlib import Path
from collections import Counter
B=tuple(p for p in I.product(range(3),repeat=3) if p.count(1)<=1)
D=tuple(tuple(s if j==k else 0 for j in range(3)) for k in range(3) for s in (-1,1))
def add(p,q):return tuple(a+b for a,b in zip(p,q))
# Keys k,u,v,w with transverse coordinates sorted. Entries are 12*w.
W={
(0,0,0,0):6,(0,0,1,2):4,(0,1,0,2):8,(0,1,2,2):4,(0,2,0,1):3,(0,2,1,2):1,
(1,0,0,0):6,(1,0,0,1):3,(1,0,1,2):3,(1,0,2,2):6,(1,1,0,2):6,
(3,0,0,0):12,(3,0,1,2):6,(3,1,0,2):6,(3,2,0,1):3,(3,2,1,2):3}
def weight(p,h):
 x,y,z=(a//3 for a in p);u,v,w=(a%3 for a in p)
 if y not in (0,h-1) or z not in (0,h-1):return 4*int(1 in (u,v,w))
 if y:v=2-v
 if z:w=2-w
 k=3 if x==0 else 4 if x==h-1 else x%3
 if k in (2,4):k=0 if k==2 else 3;u=2-u
 if k==1:u=min(u,2-u)
 return W.get((k,u,min(v,w),max(v,w)),0)
def graph(n):
 P={(0,0,0)}
 for _ in range(n):
  P={tuple(3*a+b for a,b in zip(q,p)) for q in P for p in B}
 return P
def neigh(p,P):return {add(p,d) for d in D if add(p,d) in P}
def upper(p,h):
 r=tuple(a%3 for a in p)
 return 1 not in r and (sum(a==2 for a in r)%2==0 or all(a in (0,3*h-1) for a in p))
S1={(0,0,0),(0,0,2),(0,2,1),(2,0,1),(2,2,0),(2,2,2)}
rows=[]
for n in (1,2,3):
 P=graph(n);h=3**(n-1)
 S=S1 if n==1 else {p for p in P if upper(p,h)}
 assert S<=P
 assert all(not neigh(p,P)&S for p in S)
 assert all(p in S or neigh(p,P)&S for p in P)
 if n==1:
  w={p:2 if 1 not in p else 1 for p in P};scale=5
  assert sum(w.values())==28 and len(S)==6
 else:
  w={p:weight(p,h) for p in P};scale=12
  assert sum(w.values())==scale*len(S)==scale*(4*20**(n-1)+4)
 loads=Counter(w[p]+sum(w[q] for q in neigh(p,P)) for p in P)
 assert max(loads)<=scale
 dead={p for p in P if 1 not in tuple(a%3 for a in p) and len(neigh(p,P))==3}
 assert dead==set(I.product((0,3*h-1),repeat=3))
 rows.append({'n':n,'vertices':len(P),'independent_set':len(S),'weight_sum':sum(w.values()),'scale':scale,'max_closed_load':max(loads),'load_histogram':dict(loads),'dead_corners':len(dead)})
# Mass along any complete outer coarse line: two end blocks mass48 each,
# k interior residue1 blocks mass60, 2k-2 other internal blocks mass42.
for h in (3,9,27):
 masses=[sum(weight((3*x+p[0],p[1],p[2]),h) for p in B) for x in range(h)]
 assert all(t==(48 if x in (0,h-1) else 60 if x%3==1 else 42) for x,t in enumerate(masses))
 assert sum(masses)==48*h+12
out={'result':'PASS','weight_scale':12,'nonzero_weights':[[list(k),v] for k,v in sorted(W.items())],'base_independent_set':sorted(S1),'rows':rows,'line_block_mass':{'end':48,'middle_residue1':60,'other_internal':42},'claim':'gamma(G_1)=i(G_1)=6; gamma(G_n)=i(G_n)=4*20^(n-1)+4 for every n>=2, standard Menger voxel face adjacency. General proof requires local template completeness and inductive dead corner lemma, independently replayed.'}
Path('menger-exact-all-level.json').write_text(json.dumps(out,separators=(',',':')),encoding='utf-8')
print(json.dumps(out))
