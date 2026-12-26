"""Compare exact knapsack optimization on paths and cycles with all reduced trees."""
from hierarchy import trees
from fractions import Fraction as F
def powself(x): return x**x

def optimize(n,path,pure):
    # memoize lists of children, retaining the minimum product per triple.
    count = 2 if path else 0
    best = {}
    for m in range(1,n+1):
        partial = {(0,0,0,0):F(1)}
        for u in range(0,m):
            tasks = tuple((k,w) for k,w in partial.items() if k[0]==u)
            for (_,e,flow,t),cost in tasks:
                for (sz,end,bdy),v in best.items():
                    if sz+u > m or e+end > count: continue
                    key=(u+sz,e+end,flow+bdy,min(t+1,2))
                    if key not in partial or cost*v<partial[key]:
                        partial[key]=cost*v
        for i in range(min(m,count)+1):
            if i>count or m-i>n-count: continue
            bdy=0 if m==n else (1 if i==1 else 2)
            choices=[]
            if (pure or m==1) and (pure or m<n):
                if pure:
                    w=2*m-i
                    choices.append(F(powself(w+bdy),powself(bdy)**2))
                else:
                    choices.append(F(1))
            for (u,e,w,t),cost in partial.items():
                if u==m and e==i and t==2:
                    choices.append(cost*F(powself(w+bdy),powself(bdy)**2))
            if choices:
                best[m,i,bdy]=min(choices)
    return best[n,count,0]

def exhaustive(n,path,pure):
    root=(1<<n)-1
    edges=[(1<<i,1<<(i+1)) for i in range(n-1)]
    if not path: edges.append((1,1<<(n-1)))
    out={s:sum(bool(s&i)!=bool(s&j) for i,j in edges) for s in range(1,root+1)}
    def evaltree(B):
        num=den=1
        for s,children in B:
            num*=powself(out[s]+sum(out[c] for c in children))
            den*=powself(out[s])**2
            if pure and any(c & (c-1) for c in children):
                for c in children:
                    if c & (c-1)==0:
                        num*=powself(2*out[c])
                        den*=powself(out[c])**2
        return F(num,den)
    return min(map(evaltree,trees(root)))
for n in range(2,8):
    for path in (True,False):
        if n==2 and not path: continue
        for pure in (True,False):
            a=optimize(n,path,pure)
            b=exhaustive(n,path,pure)
            assert a==b,(n,path,pure,a,b)
    print(n,len(trees((1<<n)-1)), 'passed')
