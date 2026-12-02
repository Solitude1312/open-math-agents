from itertools import permutations
# a apex; b center; c, d outer left/right; e,f inner left/right; g,h bottom left/right.
edges={'ab','ag','ah','bc','bd','cd','ce','eh','df','fg','gh'}
def edge(x,y):return ''.join(sorted((x,y))) in edges
cycles={}
for k in (4,8):
 cycles[k]=[w for tup in permutations('abcdefgh',k) if (w:=''.join(tup))[0]==min(w) and w[1]<w[-1] and all(edge(w[j-1],w[j]) for j in range(k))]
print(cycles)
assert all(edge(i,j) for i,j in zip('cehagfdb','ehagfdbc'))
