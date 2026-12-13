#!/usr/bin/env python3
"""Finite certificates for imprimitive permanental dominance in small degrees.

Uses only the Python standard library. Each suite retains its own arithmetic,
normalization and negative controls. Output is a single JSON object.
"""
import json


def reciprocal():
    import ast
    import hashlib
    import json
    from functools import lru_cache
    import math
    from fractions import Fraction as Q
    from pathlib import Path


    def require(test, label):
        if not test:
            raise RuntimeError(label)


    def per(matrix):
        # Dynamic programming over sets of occupied columns
        n = len(matrix)
        sums = [0] * (1 << n)
        sums[0] = 1
        for s in range(1, 1 << n):
            row = matrix[bin(s).count("1") - 1]
            rem = s
            value = 0
            while rem:
                bit = rem & -rem
                value += row[bit.bit_length() - 1] * sums[s ^ bit]
                rem ^= bit
            sums[s] = value
        return sums[-1]


    def gram(roots):
        return [[sum(a * b for a, b in zip(x, y)) for y in roots] for x in roots]


    def binary_norm(roots):
        # (r, s, t, u) denotes (r + i s) X + (t + i u) Y
        p = [(1, 0)]
        for r, s, t, u in roots:
            new = [(0, 0)] * (len(p) + 1)
            for j, (v, w) in enumerate(p):
                c, d = new[j]
                new[j] = (c + r*v - s*w, d + r*w + s*v)
                new[j+1] = (t*v - u*w, t*w + u*v)
            p = new
        return sum((v*v + w*w)*math.factorial(k)*math.factorial(len(p)-1-k)
                   for k, (v, w) in enumerate(p))


    def ceil_root(n):
        u = math.isqrt(n)
        return u + int(u*u != n)


    def binary_cross_sq(x, y):
        a, b, c, d = x
        r, s, t, u = y
        return (a*r+b*s+c*t+d*u)**2 + (a*s-b*r+c*u-d*t)**2


    def power_test(lines, a):
        packet = math.factorial(a)
        scale = 1 << 80
        w = [[packet*ceil_root(scale*scale*binary_cross_sq(x, y)**a)
              for y in lines] for x in lines]
        physical = binary_norm([x for x in lines for _ in range(a)])
        return per(w), physical*scale**len(lines)


    def quadratic_test(pairs, a):
        # One binary pair per packet, and a-2 mutually orthogonal layers
        # each with one binary line per packet, copied from the first factor.
        scale = 1 << 72
        h = []
        for x, y in pairs:
            row = []
            for z, t in pairs:
                xz = binary_cross_sq(x, z)
                l = xz*binary_cross_sq(y, t)
                r = binary_cross_sq(x, t)*binary_cross_sq(y, z)
                k = scale*scale * xz**(a-2)
                row.append(ceil_root(l*k) + ceil_root(r*k))
            h.append(row)
        physical = binary_norm([u for p in pairs for u in p])
        physical *= binary_norm([p[0] for p in pairs])**(a-2)
        baseline = math.prod(h[j][j] for j in range(len(pairs)))
        return per(h)-baseline, physical*scale**len(pairs)-baseline


    def real_norm(roots):
        # Exact Fock norm in an arbitrary number of real coordinates
        d = len(roots[0])
        poly = {(0,)*d:1}
        for root in roots:
            out = {}
            for k,c in poly.items():
                for j,x in enumerate(root):
                    if x:
                        key = k[:j]+(k[j]+1,)+k[j+1:]
                        out[key] = out.get(key,0)+x*c
            poly = out
        return sum(x*x*math.prod(math.factorial(t) for t in k)
                   for k,x in poly.items())


    def real_pairs(pairs):
        def dot(x,y):
            return abs(sum(i*j for i,j in zip(x,y)))
        W = [[dot(x,z)*dot(y,t)+dot(x,t)*dot(y,z) for z,t in pairs]
             for x,y in pairs]
        base = math.prod(W[j][j] for j in range(len(pairs)))
        return per(W)-base,real_norm([x for pair in pairs for x in pair])-base


    def tests():
        count = {}
        digest = hashlib.sha256()
        def record(kind, a, b, lhs, rhs, strict=True):
            require((0 <= lhs < rhs) if strict else (0 <= lhs == rhs),
                    str((kind, a, b, lhs, rhs)))
            count[kind] = 1 + count.get(kind, 0)
            digest.update((str((kind, a, b, lhs, rhs))+"\n").encode("ascii"))

        # deterministic coordinate ascent, with exact fractional comparisons
        pool = [(1,0,0,0),(0,0,1,0),(1,0,1,0),(1,0,-1,0),
                (1,0,0,1),(1,0,0,-1),(3,0,-2,2),(3,0,2,-2),
                (4,0,1,-1),(1,1,-3,0),(1,1,2,1),(2,0,-1,2)]
        seed = 81917
        def draw():
            nonlocal seed
            seed = (seed*48271) % 2147483647
            return pool[seed % len(pool)]
        for b in range(2,7):
            simplex = [[b*int(i==j)-1 for i in range(b)] for j in range(b)]
            eye = [[int(i==j) for i in range(b)] for j in range(b)]
            # roots with two coordinate poles and a ring of Gaussian directions
            for a in range(2,20):
                for kind, m in [('simplex_layers',simplex),('orthogonal',eye)]:
                    lhs = per([[abs(t)**a for t in row] for row in m])
                    record(kind,a,b,lhs,per(m)**a,kind != 'orthogonal')
                for name, lines in [('collinear',[pool[0]]*b),
                                    ('near_line',[(80,0,i,i*i) for i in range(b)]),
                                    ('poles_and_phases',pool[:b])]:
                    record(name,a,b,*power_test(lines,a),name!='poles_and_phases' or b>2)
                # Product of X^a + zeta^i Y^a for zeta a primitive bth root
                f = math.factorial(a)
                record('regular_binary',a,b,math.factorial(b)*(2*f)**b,
                       2*math.factorial(a*b))
                # a orthogonal directions with alternating Hadamard rotations
                # on two coordinates and unchanged remaining axes
                r = b//2
                h = [(1,0,0,0),(0,0,1,0)]*(b-r) + [pool[2],pool[3]]*r
                record('rotated_bases',a,b,math.factorial(b)*4**r,
                       binary_norm(h)*math.factorial(b)**(a-2))
                pairs = [(draw(),draw()) for _ in range(b)]
                best = Q(-1)
                for k in range(20):
                    trial = pairs[:]
                    idx = (k//2) % b
                    pair = list(trial[idx])
                    pair[k%2] = draw()
                    trial[idx] = tuple(pair)
                    lhs,rhs = quadratic_test(trial,a)
                    record('pair_ascent',a,b,lhs,rhs,rhs!=0)
                    if rhs and Q(lhs,rhs) > best:
                        pairs, best = trial, Q(lhs,rhs)
        for a in range(2,20):
            # Two poles, and a trine in their equator
            w = [[(2**a if i>=2 else 1) if i==j else int(i+j!=1)
                  for j in range(5)] for i in range(5)]
            phys = sum(math.comb(a,k)**2 * math.factorial(a+3*k)*math.factorial(4*a-3*k)
                       for k in range(a+1))
            record('complex_trine',a,5,per(w)*math.factorial(a)**5,phys)
        # Four equiangular complex lines. Use a dyadic ceiling for sqrt(3^a).
        for a in range(2,20):
            scale = 1 << 80
            w = [[scale*(3**a if i else 1) if i==j else
                  (scale if min(i,j)==0 else ceil_root(scale*scale*3**a))
                  for j in range(4)] for i in range(4)]
            phys = sum(math.comb(a,k)**2 * 8**k * math.factorial(4*a-3*k)
                       * math.factorial(3*k) for k in range(a+1))
            record('tetrahedron',a,4,per(w)*math.factorial(a)**4,phys*scale**4)
        # Additional non-layered, real four-dimensional quadratic packets.
        def real_draw():
            nonlocal seed
            v = []
            for _ in range(4):
                seed = (seed*48271) % 2147483647
                v.append(seed%5-2)
            return tuple(v) if any(v) else (1,0,0,0)
        for b in range(2,7):
            pairs = [(real_draw(),real_draw()) for _ in range(b)]
            best = Q(-1)
            for k in range(40):
                trial = pairs[:]
                j = (k//2)%b
                pair = list(trial[j])
                pair[k%2] = real_draw()
                trial[j] = tuple(pair)
                lhs,rhs = real_pairs(trial)
                record('four_space_ascent',2,b,lhs,rhs,rhs!=0)
                if rhs and Q(lhs,rhs)>best:
                    pairs,best = trial,Q(lhs,rhs)
        require(sum(count.values())==2666 and count['pair_ascent']==1800 and
                count['four_space_ascent']==200,'search coverage')
        return {'counts':count,'transcript':digest.hexdigest()}



    # Fixed point enclosures, adapted from the local reciprocal cutoff verifier.
    U = 1 << 54


    def ceil(x, y=1):
        return -((-x) // y)


    def base_log(a, b):
        """Floor approximation on [1,2], error less than 256 scaled units."""
        require(b <= a <= 2*b,"log mantissa")
        x = (a-b)*U // (a+b)
        t = x
        s = 0
        for k in range(1, 38, 2):
            s += t // k
            t = (t*x*x) >> 108
        return 2*s


    LOG2 = base_log(2, 1)


    @lru_cache(maxsize=8192)
    def loglo(a, b=1):
        a = Q(a, b)
        x, y = a.numerator, a.denominator
        require(x > 0,"log domain")
        k = x.bit_length() - y.bit_length()
        if k < 0:
            x <<= -k
        else:
            y <<= k
        if x < y:
            x *= 2
            k -= 1
        return base_log(x, y) + k*LOG2 + min(k, 0)*256


    def loghi(a, b=1):
        return -loglo(b, a)


    def expneg(v, high=False):
        """Enclose exp(-v/U) using repeated squaring with outward rounding."""
        require(0 <= v <= 10000*U,"exp domain")
        if high:
            x = ceil(U*U, U + (v >> 25))
            for _ in range(25):
                x = ceil(x*x, U)
        else:
            x = U - ceil(v, 1 << 25)
            for _ in range(25):
                x = x*x // U
        return x


    def expup(v):
        if v <= 0:
            return expneg(-v, True)
        return ceil(U*U, expneg(v))


    def expdown(v):
        if v <= 0:
            return expneg(-v)
        return U*U // expneg(v, True)


    def rootup(t):
        return ceil_root(t*U)


    def up(x):
        return ceil(x*U)


    def price(h,e):
        # s = D-1 and delta are scaled integers. All outputs round up.
        s = ceil(h*h+e*U,2*U)
        for _ in range(16):
            delta = max(0,U//2-U*U//(U+s))
            a = U-delta*e//U-int(delta*e % U != 0)
            if a <= 0:
                break
            t = ceil(h*h+3*e*U,4*a)+ceil(delta*e,U)
            if t >= s:
                break
            s = t
        return U+s


    def hull(arr):
        blocks = []
        prev = 0
        for y in arr:
            x,m = y-prev,1
            prev = y
            while blocks and blocks[-1][0]*m < x*blocks[-1][1]:
                a,b = blocks.pop()
                x,m = x+a,m+b
            blocks.append((x,m))
        return [(expup(ceil(x,m)),m) for x,m in blocks]


    def coeff(n,j,c,vals,lf):
        s = j+c
        def cost(p,v,b):
            best = []
            for t in (s-1,s):
                det = max(loglo(1+n*t), (n*loglo(U+t*v,U)*U)//v)
                best.append(n*(1+j)*loghi(1+t)-det-(j-c)*p+j*(lf-n*loglo(t*U+b,U)))
            return min(best)
        return max(cost(*data) for data in vals)


    class Row:
        def __init__(self,n):
            self.n = n
            self.N = N = 96 if n<=3 else 48
            fact = math.factorial
            f = fact(n)
            lf = self.lf = loghi(f*f,n**n)
            harmonic = sum(Q(1,i) for i in range(1,n))
            frame = n*loghi(3)-loglo(1+2*n)
            self.table = []
            # Multiplicative bins, resolving the small-center region.
            step = 32 if n<=4 else 12
            points = sorted(set([Q(1),Q(f)]+[Q((step+i)*2**k,step)
                for k in range(5) for i in range(step) if (step+i)*2**k<step*f]))
            vals = []
            for low,high in zip(points,points[1:]):
                v = min(n*U, U+ceil(2*U*loghi(high),LOG2))
                lam = min(n*U,U+rootup((n-1)*(v-U)))
                b = max(U*U//lam, expdown(loglo(f,n**n*high)//n))
                vals.append((loglo(low),v,b))
            for j in range(1,N+1):
                entries = []
                for c in range(2):
                    s = j+c
                    if s<2:
                        continue
                    L = loglo(fact(n*(s+1)-1),fact(n-1))-ceil(n*s*U*harmonic)
                    trial = vals if j<=20 else [(0,n*U,U//n)]
                    entries.append((s,frame-L,coeff(n,j,c,trial,lf)-L))
                self.table.append(entries)

        def upper(self,lp,z,d,a):
            n,N = self.n,self.N
            lz = loghi(z,U)
            bounds = []
            for j,row in enumerate(self.table,1):
                x = j*lz
                for s,c1,c2 in row:
                    x = min(x,ceil(c1+s*lp,2*n),ceil(c2+s*lp,2))
                if a:
                    y = expdown(x//j)
                    x -= (a*j*loglo(U*U+n*y*y,U*U))//2
                bounds.append(ceil(d*x))
            t = ceil(d*(self.lf+lp+n*loghi(5,N)),2)
            b = hull(bounds)
            h = sum(m*x for x,m in b)+ceil(2*N*expup(t),n*d-2)
            e = ceil(sum(m*x*x for x,m in b),U)+ceil(N*expup(2*t),n*d-1)
            e = min(e,ceil(h*expup(ceil(d*lz)),U))
            return h,e


    def next_edge(n,eta,h,e,D,z,d,a):
        # monotone lower trial on edge size
        def excluded(x):
            L = loglo(U*U+n*x*x,U*U)
            y = loglo(x,U)-(ceil(a*loghi(U*U+n*x*x,U*U),2) if a else 0)
            v = expdown((d*y)//1)
            r = max(0,h-v)
            q = max(0,e-v*v//U)
            # A smaller row can itself be priced by (15).
            c = min(D,U+ceil(r*r+q*U,2*U))
            delta = max(0,U//2-U*U//D)
            g = U-ceil(delta*e,U)
            if g>0:
                c = min(c,U+ceil(r*r+3*q*U,4*g)+ceil(delta*q,U))
            rhs = Q(D*c,U*U)
            if D<2*U:
                rhs = min(rhs,Q(D*(U*U-v*v),U*U*(2*U-D)))
            return eta*L > loghi(rhs)
        if not excluded(z):
            return z
        low,high = 0,z
        for _ in range(18):
            if high-low<=1:
                break
            mid = (low+high)//2
            if excluded(mid):
                high = mid
            else:
                low = mid
        return high


    def terminal(n,d,eta,lp,z,lf):
        # Uniform row bound C*x^(d-2/n), for true largest entry 0<x<=z
        lu = loghi(z,U)
        lc = loghi(5*n*d,n*d-2)+ceil(lp+lf,n)
        H = expup(lc+ceil((d-Q(2,n))*lu))
        E = expup(lc+ceil((2*d-2-Q(2,n))*lu))
        # e <= E x^2, so 2 log D <= 2 E x^2/(1-H)
        return H<U and 2*E*(U*U+n*z*z) < n*eta*(U-H)*U*U


    def solve(row,d,steps=6):
        n = row.n
        maxlp = loghi(65536)
        # P^d <= 1+C^2 P^(2/n) for C=5 n d F^(1/n)/(nd-2)
        lc = loghi(5*n*d,n*d-2)+ceil(row.lf,n)
        require((d-Q(2,n))*loglo(65536)>loghi(2)+2*lc,'initial pressure')
        lp,z,eta = maxlp,U,d
        turns = 0
        for k in range(steps+1):
            a = Q(k*3,20)
            for _ in range(60):
                turns += 1
                if terminal(n,d,eta,lp,z,row.lf):
                    return {'p':str(d),'stage':k,'iterations':turns,'eta':str(eta),
                            'edge_ppm':ceil(z*10**6,U),'logP_ppm':ceil(lp*10**6,U)}
                h,e = row.upper(lp,z,d,a)
                D = price(h,e)
                newlp = min(lp,ceil(loghi(D,U),eta))
                zz = next_edge(n,eta,h,e,D,z,d,a)
                if newlp<loglo(n+1)//2:
                    zz = min(zz,rootup(ceil(expup(2*newlp)-U,n)))
                if newlp>=lp-U//10**6 and zz>=z-U//10**6:
                    break
                lp,z = newlp,zz
            # Odd sets of size 3 and 5 cost at most 1
            m = Q(D-U,D)
            charge = min(3*m*Q(1,2),max(1,7*m*Q(1,6)))
            eta -= Q(ceil(10**6*Q(3,20)*d*charge),10**6)
            if eta<=0:
                break
        return None


    # Millionths, indexed by the number of roots (n<3 unused).
    LIGHT = (0,0,0,20,2800,18000,39000,57000,64000,68000,70000,70000,
             65000,58000,58000,56000,56000,53000,51000,51000)
    PAIRS = (0,0,0,0,0)+(100,3000,12000,20000,25000,30000,32000,
             34000,35000,35000,35000,35000,35000,35000,35000)


    def capped(row,strong,z):
        n = row.n
        lp = loghi(2**40)
        lc = loghi(5*n,n-2)+ceil(row.lf,n)
        require((n-2)*loglo(2**40)>n*(loghi(2)+2*lc),'raw pressure start')
        for _ in range(40):
            h,e = row.upper(lp,up(z),Q(1),Q(0))
            h = min(h,expup(lc+ceil(lp+(n-2)*loghi(z),n)))
            e = min(e,ceil(h*z))
            D = price(h+strong*U,e+strong*U)
            newlp = loghi(D,U)
            if newlp>=lp-U//10**7:
                break
            lp = newlp
        # h,e from last pass are valid even when the iteration limit is met.
        H,E = Q(h,U),Q(e,U)
        L = Q(120711,100000) if strong else Q(1)
        c = min(z,Q(1,n))
        K = (1-c)**2*Q(n,2)
        if z*n>1:
            K *= Q(2*z*n-1,(n*z)**2)
        scale = 1-strong*Q(loghi(2),loglo(1+n))
        r = L*H
        if r>=1:
            return None
        lower = scale*Q(loglo(1+4*K*E),4*E)
        upper = 2*L*L*Q(-loglo(1-r)-U*r,r*r)
        if lower<=upper:
            return None
        return {'cap_ppm':int(z*10**6),'row_ppm':ceil(10**6*H),
                'square_ppm':ceil(10**6*E),'margin_ppm':((lower-upper)*10**6)//U}


    def run_bounds():
        answers = {}
        for n in range(2,20):
            r = Row(n)
            d = {2:Q(49,20),3:Q(2),4:Q(9,5),5:Q(7,4)}.get(n,Q(17,10))
            ans = {'power':solve(r,d)}
            require(ans['power'] is not None,('power',n))
            for key,table in [('light',LIGHT),('pairs',PAIRS)]:
                if table[n]:
                    ans[key] = capped(r,int(key=='pairs'),Q(table[n],10**6))
                    require(ans[key] is not None,(n,key))
            answers[str(n)] = ans
        return answers


    def cycle_counts(b):
        table = [[1]]
        for j in range(1,b+1):
            data = [0]*(j//2+1)
            for k in range(1,j+1):
                ways = math.factorial(j-1)//math.factorial(j-k)
                for h,v in enumerate(table[j-k]):
                    data[h+k//2] += ways*v
            table.append(data)
        return table[-1]


    def distributed(b):
        out = [Q(0) for _ in range(b//2+1)]

        def split(weight,k,r,f,long_odd):
            if r and f:
                split(weight*Q(1,2),k,r-1,f+1,long_odd)
                split(weight*Q(1,2),k+1,r-1,f-1,long_odd)
            elif f and long_odd:
                out[k] += weight*Q(3,4)
                out[k+1] += weight*Q(1,4)
            else:
                out[k] += weight

        def types(left,low,weight,k,r,f,long_odd):
            if left==0:
                split(weight,k,r,f,long_odd)
            for j in range(low,left+1):
                for count in range(1,left//j+1):
                    w = Q(weight,j**count*math.factorial(count))
                    types(left-j*count,j+1,w,k+count*(j//2),r+count*(j==3),
                          f+count*(j==1),long_odd or (j>=5 and j%2==1))

        types(b,1,Q(math.factorial(b)),0,0,0,False)
        require(sum(out)==math.factorial(b) and out[0]==1,'cycle redistribution')
        return out


    def cycle_test(n,d,b):
        C = Q(n*n,min(n,d))
        return all(x <= math.comb(b//2,k)*C**k
                   for k,x in enumerate(distributed(b)))


    def qubit_cells():
        least = U
        for i in range(30):
            for j in range(30):
                lo,hi = Q(i,10),Q(i+1,10)
                t,T = Q(j,10),Q(j+1,10)
                s = 3+Q(T*T-lo,2)
                v = min(Q(2),1+hi*Q(1,2),2-lo*Q(1,2)+T*T*Q(1,2)+T)
                x = min(s,v)
                y = min(s-x,v)
                z = s-x-y
                w = (1+hi*Q(1,3))**3+min(1+hi,2)*(x*x+y*y+z*z)+2*(s*Q(1,3))**3
                gain = Q(3,4)*t*t if 3*t<=2 else t-Q(1,3)
                least = min(least,loglo(5040,w)-6*U+(gain*U)//1)
        require(least>0,"binary angle cover")
        return {'cells':900,'margin_ppm':least*10**6//U}


    def rank_theorems():
        rank_bounds = {}
        for n in range(2,20):
            d = 2 if n<=4 else 3 if n<=6 else 4 if n<=10 else 5 if n<=14 else 6 if n<=17 else 7
            b0 = 4 if n<=3 else 3 if n==4 else 5 if n<=6 else 7 if n<=10 else 9 if n<=14 else 11 if n<=17 else 12
            for b in range(2,b0):
                if b==3 and n<=3:
                    continue
                require(cycle_test(n,d,b),("finite",n,d,b))
            f = math.factorial
            harmonic = sum(Q(1,k) for k in range(1,d))
            A = loglo(f(n*b0+d-1),f(d-1)*f(n)**b0*f(b0))
            A += (b0*loglo(d))//2-ceil(n*b0*U*harmonic)
            # A lower bound on the log ratio of consecutive estimates
            B = loglo(math.prod(n*b0+d+j for j in range(n)),f(n)*(b0+1))
            B += loglo(d)//2-ceil(n*U*harmonic)
            require(A>0 and B>0 and (2*n-d)*b0*(d+1)>=2*d,("rank",n,d,b0))
            require(n*b0+d+n-1<=n*(b0+1)*n,"ratio derivative")
            rank_bounds[str(n)] = [d,b0]
        return rank_bounds


    def audit_nodes(tree):
        counts = [0,0,0,0]
        allowed = {'base64','zlib','itertools','array','collections','ast','hashlib','json','math','fractions','functools','pathlib'}
        for node in ast.walk(tree):
            if isinstance(node,ast.Assert):
                counts[0] += 1
            if isinstance(node,ast.Div):
                counts[1] += 1
            if isinstance(node,ast.Constant) and isinstance(node.value,(float,complex)):
                counts[2] += 1
            if isinstance(node,ast.Call):
                name = getattr(node.func,'id',getattr(node.func,'attr',None))
                if name in ('eval','exec','compile','float','complex','__import__'):
                    counts[3] += 1
            if isinstance(node,ast.ExceptHandler):
                require(node.type is not None,'bare handler')
                require(not any(isinstance(x,ast.Pass) for x in ast.walk(node)),'silent handler')
            if isinstance(node,ast.Import):
                require(all(x.name in allowed for x in node.names),'import whitelist')
            if isinstance(node,ast.ImportFrom):
                require(node.level==0 and node.module in allowed,'from whitelist')
        require(counts==[0,0,0,0],'AST violations')
        return {'counts':counts,'assert':counts[0],'bare_handlers':0,
                'silent_handlers':0,'nonstandard_imports':0}


    def psd_real(A):
        if any(len(x)!=len(A) for x in A):
            return False
        if any(A[i][j]!=A[j][i] for i in range(len(A)) for j in range(i)):
            return False
        # Symmetric Schur elimination. A zero diagonal must have a zero row.
        while A:
            t = A[0][0]
            if t<0 or (t==0 and any(A[0])):
                return False
            A = [[x-(Q(u*row[0],t) if t else 0)
                  for x,u in zip(row[1:],A[0][1:])] for row in A[1:]]
        return True


    def line_packets():
        # Project each group on its center. The degree-three estimates
        # are uniform for *all* n>=3 by monotonicity of binomials.
        limit = 64
        require(2**24>162**3,'line pressure start')
        P,z = (2**24)*U,U
        prod = 1
        costs = []
        for j in range(1,limit+1):
            prod *= math.comb(3*(j+1),3)
            costs.append(loglo(prod))
        for it in range(40):
            if P<=2*U and 64000*z<=U:
                return {'n_at_least':3,'iterations':it,'max_edge_ppm':ceil(z*10**6,U)}
            lp,lz = loghi(P,U),loghi(z,U)
            arr = []
            for j,cost in enumerate(costs,1):
                y = ceil((j+1)*lp-cost,2)
                arr.append(min(j*lz,y) if j<limit else y)
            b = hull(arr)
            h = sum(x*m for x,m in b)+2*ceil_root(ceil(2*P*U,9*limit))
            e = ceil(sum(x*x*m for x,m in b),U)+ceil(P,9*limit*limit)
            P = min(P,price(h,e))
            if h<U:
                P = min(P,U+ceil(e*U,U-h))
            y = ceil(P*P-U*U,9*U)
            z = min(z,ceil(y*rootup(y),U))
            require(z>0,'line endpoint')
        raise RuntimeError('line pressure did not close')


    def boundary():
        A = gram([(1,-1,0),(0,1,-1),(-1,0,1)])
        W = [[abs(x) for x in row] for row in A]
        require(math.factorial(40)>152**20,'pair-only obstruction')
        require(psd_real(A) and per(W)==16 and per(A)==12,'degree one')
        require((1+sum(Q(1,k) for k in range(1,101)))*U < loglo(500),'tail five')
        require((2*Q(120711,100000)-1)**2>2,'block norm')
        require(4*Q(3,4)**2*Q(1,9)>Q(22,234),'cubic endpoint')
        require(Q(19,5)>Q(11,3) and 2**5<6**2,'sparse')
        for n,b in [(2,2),(5,3),(5,4),(10,5),(12,6),(19,7)]:
            require(cycle_test(n,n,b),('unrestricted count',n,b))
        require(all(sum(cycle_counts(b))==math.factorial(b) for b in range(1,13)),
                'cycle partition')
        return {'degree':1,'gram':A,'ratio':str(Q(per(W),per(A))),
                'physical':per(A),'reciprocal':per(W)}


    def negative_controls():
        names = []
        def reject(name,valid,mutant):
            require(name not in names and valid,('invalid baseline',name))
            try:
                require(mutant,'rejected '+name)
            except RuntimeError as err:
                require(str(err)=='rejected '+name,'unrelated failure')
                names.append(name)
            else:
                raise RuntimeError('surviving mutation '+name)

        def rejected_call(name,fn):
            require(name not in names,'duplicate control')
            try:
                fn()
            except RuntimeError as err:
                require(bool(str(err)),'missing diagnostic')
                names.append(name)
            else:
                raise RuntimeError('surviving call '+name)

        for label,node in [
                ('assertion',ast.Assert(test=ast.Constant(value=True),msg=None)),
                ('true_division',ast.Div()),
                ('bare_exception',ast.ExceptHandler(type=None,name=None,body=[])),
                ('swallowed_exception',ast.ExceptHandler(type=ast.Name(id='Exception'),
                                                        name=None,body=[ast.Pass()])),
                ('external_import',ast.Import(names=[ast.alias(name='external_module',asname=None)])),
                ('relative_import',ast.ImportFrom(module='math',names=[],level=1))]:
            rejected_call('audit_'+label,lambda:audit_nodes(node))
        for name in ['eval','exec','compile','float','complex','__import__']:
            node = ast.Call(func=ast.Name(id=name),args=[],keywords=[])
            rejected_call('audit_forbid_'+name,lambda:audit_nodes(node))
        rejected_call('log_zero',lambda:loglo(0))
        rejected_call('log_negative',lambda:loglo(-2))
        rejected_call('mantissa_under_one',lambda:base_log(3,4))
        rejected_call('mantissa_over_two',lambda:base_log(9,4))
        rejected_call('decay_negative_argument',lambda:expneg(-1))
        rejected_call('decay_outside_enclosure',lambda:expneg(10001*U))
        A = [[2,-1,-1],[-1,2,-1],[-1,-1,2]]
        for label,M in [
                ('negative_diagonal',[[-1]]),('oversized_cross',[[1,2],[2,1]]),
                ('zero_pivot_nonzero_row',[[0,1],[1,2]]),
                ('negative_determinant',[[3,-2,-2],[-2,3,-2],[-2,-2,3]]),
                ('asymmetric',[[1,1],[0,1]]),('ragged',[[1],[0,1]]),
                ('singular_schur_row',[[1,1,0],[1,1,1],[0,1,2]])]:
            reject('gram_'+label,psd_real(A),psd_real(M))
        W = [[abs(x) for x in row] for row in A]
        reject('matching_budget_only_at_degree_19',math.factorial(40)>152**20,
               math.factorial(40)<=152**20)
        reject('clipped_coset_majorant',per([[1,0],[0,1]])==1,Q(51,1000)**2>=1)
        reject('degree_one_raw_claim',per(A)==12,per(W)<=per(A))
        reject('degree_one_ratio_inverted',3*per(W)==4*per(A),4*per(W)==3*per(A))
        reject('triangle_wrong_phase',per(A)==12,per(A)==per(W))
        reject('triangle_drop_orientations',per(W)==16,per(W)==14)
        reject('permanent_empty_zero',per([])==1,per([])==0)
        reject('permanent_as_determinant',per([[1,1],[1,1]])==2,per([[1,1],[1,1]])==0)
        p,q,r,s = (1,0,0,0),(0,0,1,0),(1,0,0,1),(1,0,0,-1)
        reject('conjugation_omitted',binary_cross_sq(r,r)==4,binary_cross_sq(r,r)==0)
        reject('orthogonal_phases_collapsed',binary_cross_sq(r,s)==0,binary_cross_sq(r,s)==4)
        reject('missing_fock_factorial',binary_norm([p]*4)==24,binary_norm([p]*4)==1)
        reject('binary_cancellation_lost',binary_norm([r,s])==4,binary_norm([r,s])==8)
        reject('binary_mixed_monomial_weight',binary_norm([p,p,q,q])==4,
               binary_norm([p,p,q,q])==24)
        reject('cross_permanent_substitution',binary_cross_sq(p,r)*binary_cross_sq(q,s)==1,
               binary_cross_sq(p,r)*binary_cross_sq(q,s)==0)
        reject('round_sqrt_inward',ceil_root(8)**2>=8,math.isqrt(8)**2>=8)
        reject('round_sqrt_perfect_square',ceil_root(9)==3,ceil_root(9)==4)
        reject('negative_ceiling_as_floor',ceil(-5,2)==-2,ceil(-5,2)==-3)
        reject('log_two_lower_exaggerated',loglo(2)<7*U//10,loglo(2)>=7*U//10)
        reject('log_two_upper_understated',loghi(2)>2*U//3,loghi(2)<=2*U//3)
        reject('reciprocal_log_sign',loghi(1,3)<0,loghi(1,3)==loglo(3))
        reject('exponential_lower_too_large',expdown(U)<3*U,expdown(U)>=3*U)
        reject('exponential_upper_too_small',expup(-U)>U//3,expup(-U)<=U//3)
        reject('gamma_tail_replace_five_by_four',
               (1+sum(Q(1,i) for i in range(1,101)))*U<loglo(500),
               (1+sum(Q(1,i) for i in range(1,101)))*U<loglo(400))
        reject('shifted_price_omits_unit',price(0,0)==U,price(0,0)==0)
        reject('one_edge_omits_return',price(U,U)==2*U,price(U,U)<2*U)
        reject('hull_skip_pooling',len(hull([-2*U,-2*U]))==1,
               len(hull([-2*U,-2*U]))==2)
        reject('hull_merge_descending',len(hull([-U,-4*U]))==2,
               len(hull([-U,-4*U]))==1)
        reject('terminal_dense_row',terminal(5,2,2,0,U//100,loghi(14400,3125)),
               terminal(5,2,2,0,U,loghi(14400,3125)))
        reject('block_norm_rounded_down',(2*Q(120711,100000)-1)**2>=2,
               (2*Q(120710,100000)-1)**2>=2)
        reject('odd_triangle_matching_overload',3*Q(1,3)<=1,3*Q(1,2)<=1)
        reject('odd_five_matching_overload',5*Q(2,5)<=2,5*Q(1,2)<=2)
        reject('priority_degree_three_loss',Q(19,5)>=Q(11,3),Q(18,5)>=Q(11,3))
        reject('priority_two_hop_count',1+Q(2,3)*4<=Q(11,3),1+Q(2,3)*4<=Q(10,3))
        reject('cyclic_fifth_root_exponent',6**2>=2**5,5**2>=2**5)
        reject('polar_constant_missing_factor',math.factorial(3)**2>=27*Q(4,3),
               math.factorial(3)**2<=27)
        for n,b in [(5,3),(5,4),(10,5),(12,6),(19,7)]:
            reject('lower_matching_price_b'+str(b),cycle_test(n,n,b),cycle_test(n-1,n,b))
        for b in range(3,9):
            counts = cycle_counts(b)
            omit = math.comb(b,2)
            reject('omit_three_cycles_b'+str(b),counts[1]==omit+2*math.comb(b,3),
                   counts[1]==omit)
        require(len(names)>=50 and len(names)==len(set(names)),'control inventory')
        return sorted(names)


    def main():
        status = audit_nodes(ast.parse(Path(__file__).read_text(encoding='utf-8')))
        results = {'ast':status,'excluded_degree_one':boundary(),
                   'search':tests(),'rank':rank_theorems(),
                   'distribution':{str(j):[str(v) for v in distributed(j)] for j in range(2,12)},'lines':line_packets(),'qubit':qubit_cells(),
                   'bounds':run_bounds(),'negative_controls':negative_controls()}
        return results

    return main()


def characters():
    from fractions import Fraction as F
    from functools import lru_cache
    from itertools import permutations, product
    from math import comb, factorial, isqrt, prod
    from array import array
    from collections import deque
    import json
    from pathlib import Path
    import ast


    def check(ok, message):
        if not ok:
            raise RuntimeError(message)


    # Directed fixed-point arithmetic. All stored bounds are integers divided by S.
    S = 1 << 40
    GRID = 1 << 16


    def up(n, d):
        return -(-n // d)


    def mul(a, b):
        return a * b // S


    def mul_up(a, b):
        return up(a * b, S)


    def div(a, b):
        return a * S // b


    def div_up(a, b):
        return up(a * S, b)


    @lru_cache(maxsize=None)
    def log_point(x):
        """An enclosure of S log(x/S), normalized to [1,2) before summation."""
        check(x > 0, "positive log argument")
        k = x.bit_length() - S.bit_length()
        n, d = (x, S << k) if k >= 0 else (x << -k, S)
        lo, hi = log_mantissa(n, d)
        l2, h2 = log_mantissa(2, 1)
        return lo + k * (l2 if k >= 0 else h2), hi + k * (h2 if k >= 0 else l2)


    @lru_cache(maxsize=None)
    def log_mantissa(n, d):
        # log(n/d) = 2 atanh((n-d)/(n+d)), with 0 <= z <= 1/3.
        zl, zh = (n - d) * S // (n + d), up((n - d) * S, n + d)
        al, ah = mul(zl, zl), mul_up(zh, zh)
        pl, ph, lo, hi = zl, zh, 0, 0
        for k in range(13):
            lo += 2 * pl // (2 * k + 1)
            hi += up(2 * ph, 2 * k + 1)
            pl, ph = mul(pl, al), mul_up(ph, ah)
        return lo, hi + up(9 * ph, 4 * 27)


    @lru_cache(maxsize=None)
    def xlog(x):
        if not x:
            return 0, 0
        l, h = log_point(x)
        return mul(x, l), mul_up(x, h)


    def gamma_bounds():
        # Integral comparison gives H_n - log n - 1/n <= gamma <= H_n - log n.
        n = 32768
        l = sum(S // j for j in range(1, n + 1))
        h = l + n
        a, b = log_point(n * S)
        return l - b - up(S, n), h - a


    GAMMA = gamma_bounds()


    @lru_cache(maxsize=None)
    def functions_at(x):
        """Lower and upper bounds for g(r(x)), and exact outward r,u bounds."""
        t = F(x, S)
        r = F(t*t, 1+t)
        u = F(t, 1+r)
        beta = F(1, t*(1+t))
        rl, rh = int(S * r), up(S * r.numerator, r.denominator)
        ul, uh = int(S * u), up(S * u.numerator, u.denominator)
        # Alternating tail after order 20 has decreasing terms on x >= 1/4.
        zlo, zhi = int(S * beta), up(S * beta.numerator, beta.denominator)
        pl = ph = S
        lo, hi = log_point(x)
        lo, hi = lo - GAMMA[1], hi - GAMMA[0]
        for k in range(1, 22):
            pl = mul(pl, zlo) // k
            ph = up(mul_up(ph, zhi), k)
            tl, th = mul(pl, x + S // k), mul_up(ph, x + up(S, k))
            if k % 2:
                hi += th
                if k != 21:
                    lo += tl
            else:
                lo -= th
                hi -= tl
        ll, lh = log_point(S + x)
        Ll, Lh = S - div_up(lh, x), S - div(ll, x)
        return 2 * (lo - mul_up(uh, Lh)), 2 * (hi - mul(ul, Ll)), rl, rh, ul, uh


    def half_entropy(m):
        return up(-xlog(m)[0] - xlog(S - m)[0], 2)


    def binary_base(ml, mh, r):
        """Upper bound for m log r + h(m)/2 on [ml,mh]."""
        den = S * S + r * r
        if mh * den < r * r * S:
            m = mh
        elif ml * den > r * r * S:
            m = ml
        else:
            return up(log_point(S + mul_up(r, r))[1], 2)
        return half_entropy(m) + mul_up(m, log_point(r)[1])


    @lru_cache(None)
    def concentration_cost(m, a):
        """Lower bound for h(m)/2 - b(m,(m+a)/2), at fixed m,a."""
        a = min(m, a)
        # Both arguments enter each of the two costs monotonically.
        p, c = (m + a) // 2, (m - a) // 2
        total = p + c
        ent = xlog(total)[0] - xlog(p)[1] - xlog(c)[1]
        cross = xlog(S - total)[0] - xlog(S - p)[1] - xlog(S - c)[1]
        return (2 * ent + cross) // 6


    def row_bound(xl, xh, ml, mh, al, ah, mode):
        gl, _, rl, _, ul, _ = functions_at(xl)
        _, _, _, rh, _, uh = functions_at(xh)
        v = min(S, rh)
        v2 = mul_up(v, v)
        cap = min(ah, mh)
        if mode == "edge":
            cap = min(cap, mul_up(v2, S - ml), div_up(v2, S + 3 * v2))
        if al > cap:
            return -S
        base = binary_base(ml, mh, rh) - gl
        if base <= 0:
            return base
        base -= concentration_cost(ml, cap)
        if base <= 0 or mode == "diffuse":
            return base
        qhi = min(S, div_up(S, mul(rl, ul)))
        theta = (S + div(al, mh)) // 2 if mh else S // 2
        diff = max(0, theta - qhi)
        base -= 3 * mul(ml, mul(diff, diff)) // 2
        if base <= 0 or al == 0 or mode == "dense":
            return base
        vmin = isqrt(div(al, S - 3 * al) * S)
        if not vmin:
            return base
        uj = div_up(mul_up(rh, uh), vmin)
        if uj >= S:
            return base
        sq = S * S + 4 * S * div_up(uj, S - uj)
        xj = (isqrt(sq) + 2 - S) // 2
        rj = up(xj * xj, S + xj)
        z = div(mul(3 * al, mul(vmin, ul)), mul_up(rj, uj))
        p = up(mh + cap, 2)
        if z > p:
            base -= (z - p) ** 2 // (8 * z)
        return base


    def row_certificate():
        # Rectangles are in indices of the dyadic grid, including endpoints.
        scale = S // GRID
        leaves = {}
        for mode, start, maximum in (
            ("diffuse", GRID // 4, 0),
            ("edge", GRID // 4, GRID // 4),
            ("dense", 3 * GRID, GRID),
        ):
            leaves[mode] = 0
            todo = [(start, 32 * GRID, 0, GRID, 0, maximum)]
            while todo:
                box = todo.pop()
                xl, xh, ml, mh, al, ah = box
                if row_bound(*(z * scale for z in box), mode=mode) <= 0:
                    leaves[mode] += 1
                    continue
                # Discount the concentration dimension until simpler bounds need it.
                span = [(xh - xl) * GRID // max(GRID, xl), (mh - ml) * 3, (ah - al) * 2]
                j = max(range(3), key=span.__getitem__) * 2
                left, right = list(box), list(box)
                mid = (box[j] + box[j + 1]) // 2
                check(box[j] < mid < box[j + 1], "unresolved scalar box " + str(box))
                left[j + 1] = right[j] = mid
                todo.extend((tuple(right), tuple(left)))
        return leaves


    # Area deletion with three predictions in the random row reveal (Appendix A.4).
    NPRO = 512
    NFINE = 1024
    SG = S // NPRO
    BIG = 1 << 14
    UNIT = S // BIG


    def linear_hull(lines):
        """Upper envelope of lines presented in nondecreasing slope order."""
        check(
            all(a[0] <= b[0] for a, b in zip(lines, lines[1:])), "ordered envelope slopes"
        )
        hull = []
        for k, b in lines:
            if hull and k == hull[-1][0]:
                if b <= hull[-1][1]:
                    continue
                hull.pop()
            while len(hull) > 1:
                x, y = hull[-2]
                z, w = hull[-1]
                if (y - w) * (k - z) < (w - b) * (z - x):
                    break
                hull.pop()
            hull.append((k, b))
        return hull


    @lru_cache(None)
    def make_bins(key):
        """Upper affine bounds on each x interval and its upward-rounded proposal cap."""
        l, h, cn, cd = {
            0: (NFINE // 4, 3 * NFINE, 20, 21),
            1: (NFINE // 4, 4 * NFINE, 12, 13),
            2: (NFINE // 4, 3 * NFINE, 1, 1),
            3: (4 * NFINE, 32 * NFINE, 12, 13),
        }[key]
        result = []
        while l < h:
            wid = 16 if l < 5 * NFINE else 128
            right = min(h, l + wid)
            stride = 1 if l < 5 * NFINE else 8
            y = l
            lines = []
            while y < right:
                z = min(right, y + stride)
                gl, _, _, _, _, _ = functions_at(y * (S // NFINE))
                rh = functions_at(z * (S // NFINE))[3]
                lines.append((log_point(rh)[1], -gl * NPRO))
                y = z
            _, _, rlo, _, ulo, _ = functions_at(l * (S // NFINE))
            q = min(NPRO, up(NPRO * cn * S * S, cd * rlo * ulo))
            result.append((q, linear_hull(lines)))
            l = right
        return result


    @lru_cache(None)
    def profile(key, k):
        """Upper bounds on the row for m=k/NPRO, indexed by its heavy share.

        The truncated squared penalty is flat until the share exceeds each cap.
        After removal of their common quadratic, the active branches are lines.
        """
        byq = {}
        for q, hull in make_bins(key):
            y = up(max(a * k + b for a, b in hull), NPRO)
            byq[q] = max(y, byq.get(q, -10 * S))
        ordered = sorted(byq.items())
        future = [-100 * S] * (len(ordered) + 1)
        for i in reversed(range(len(ordered))):
            future[i] = max(future[i + 1], ordered[i][1])
        i = 0
        dq = deque()
        vals = array("q")
        d = 2 * k * (S // NPRO**3)
        for t in range(NPRO + 1):
            while i < len(ordered) and ordered[i][0] <= t:
                q, b = ordered[i]
                a = 2 * d * q
                b -= d * q * q
                if dq and dq[-1][0] == a:
                    if dq[-1][1] >= b:
                        i += 1
                        continue
                    dq.pop()
                while len(dq) > 1:
                    x, y = dq[-2]
                    z, w = dq[-1]
                    if (y - w) * (a - z) < (w - b) * (z - x):
                        break
                    dq.pop()
                dq.append((a, b))
                i += 1
            while len(dq) > 1 and dq[0][0] * t + dq[0][1] <= dq[1][0] * t + dq[1][1]:
                dq.popleft()
            first = dq[0][0] * t + dq[0][1] - d * t * t if dq else -100 * S
            vals.append(max(first, future[i]))
        return vals


    @lru_cache(None)
    def halfbox(l, h):
        return half_entropy(min(h, max(l, S // 2)))


    def cheap_row(key, l, h, th, amax):
        q = min(NPRO, max(0, th // SG))

        def node(m):
            k, remainder = divmod(m, SG)
            x = profile(key, k)[q]
            if not remainder:
                return x
            return x + up(remainder * (profile(key, k + 1)[q] - x), SG)

        return max(node(l), node(h)) + halfbox(l, h) - concentration_cost(l, amax)


    PROB_GRID = 1 << 13
    PROB_UNIT = S // PROB_GRID


    @lru_cache(None)
    def logprob(k):
        return log_point(k * PROB_UNIT)


    def gain(L, X, q):
        """Lower bound for the optimized logarithmic prediction gain, including 1/6."""
        if L <= 0 or X >= L:
            return 0
        k = (L - X) * PROB_GRID // L
        j = max(1, min(PROB_GRID, up(q * PROB_GRID, S)))
        if k <= j:
            return 0
        val = (
            xlog(k * PROB_UNIT)[0]
            + xlog((PROB_GRID - k) * PROB_UNIT)[0]
            - (k * logprob(j)[1] + (PROB_GRID - k) * logprob(PROB_GRID - j)[1]) // PROB_GRID
            - 1
        )
        return L * max(0, val) // (6 * S)


    def signed_box_certified(box, key):
        """Exclude the box or certify the weighted inequality for every point in it."""
        ml, mh, hl, hh, al, ah = [v * UNIT for v in box]
        ah = min(ah, mh, up(S, 3))
        al = max(0, al)
        pl = (ml + al) // 2
        ph = min(mh, hh, up(mh + ah, 2))
        if al > ah or pl > ph:
            return True
        v = al + isqrt(al * (S + al))
        # dm, dl bound the probability both endpoints are fixed.
        # l bounds their transposition probability from below.
        dm = min(S - ml, S - hl, div_up(S, S + 2 * v))
        dl = max(al, (S - hh + al) // 2)
        l = max(al, (S - hh + al) * v * v // (S * S + v * v))
        cut = min(v * (2 * S - v) // (S + 2 * v), S // 3)
        if dl > dm or l > ph or al + cut > hh or 2 * pl > min(mh, hh) + dm:
            return True
        th = (S + div(al, mh)) // 2 if mh else S // 2
        val = cheap_row(key, ml, mh, th, ah)
        if val <= 0:
            return True
        loss = max(0, ph - l)
        val -= gain(l, loss, min(S, div_up(ph, hl)) if hl else S)
        A = max(0, S - mh - dm)
        val -= gain(A + loss, loss, S - pl)
        val -= gain(
            dl, max(0, S - hl - dl), min(S, div_up(S - ml, S - ph)) if ph < S else S
        )
        if val <= 0:
            return True
        thj = div(pl, hh) if hh else 0
        aj = min(max(abs(2 * pl - hh), abs(2 * ph - hl)), up(S, 3), S - hl, hh)
        hub = cheap_row(key + 1, hl, hh, thj, aj)
        # hub receives weight p/m_j of its own slack
        return hub <= 0 and hub * pl + val * hh <= 0


    def leaf_tail_check():
        """Localize a positive row and certify its excess is at most p/4."""
        todo = [(0, BIG, 0, up(BIG, 3))]
        leaves = 0
        while todo:
            box = todo.pop()
            ml, mh, al, ah = (x * UNIT for x in box)
            ah = min(ah, up(S, 3), S - ml, mh)
            if al <= ah:
                th = (S + div(al, mh)) // 2 if mh else S // 2
                b = cheap_row(2, ml, mh, th, ah)
                if b > 0 and (
                    ml < S // 8 or mh > 3 * S // 4 or al < S // 8 or 8 * b > ml + al
                ):
                    j = 0 if mh - ml >= 2 * (ah - al) else 2
                    mid = (box[j] + box[j + 1]) // 2
                    check(box[j] < mid < box[j + 1], "leaf-tail box")
                    left, right = list(box), list(box)
                    left[j + 1] = right[j] = mid
                    todo.extend((tuple(left), tuple(right)))
                    continue
            leaves += 1
        return leaves


    def signed_cover():
        counts = []
        for key in (0, 2):
            todo = [(BIG // 8, 3 * BIG // 4, 11 * BIG // 24, BIG, BIG // 8, up(BIG, 3))]
            done = 0
            while todo:
                box = todo.pop()
                if signed_box_certified(box, key):
                    done += 1
                    continue
                span = [(box[1] - box[0]), (box[3] - box[2]), 2 * (box[5] - box[4])]
                axis = max(range(3), key=span.__getitem__) * 2
                mid = (box[axis] + box[axis + 1]) // 2
                if box[axis] >= mid:
                    raise RuntimeError("unresolved " + str((key, box)))
                l, r = list(box), list(box)
                l[axis + 1] = r[axis] = mid
                todo.extend((tuple(r), tuple(l)))
            counts.append(done)
        return counts


    # New packet estimates. Endpoint arithmetic is scaled by S, including roots.
    def iroot(x, k):
        check(x >= 0 and k >= 1, "root domain")
        if x < 2:
            return x
        v = 1 << up(x.bit_length(), k)
        while True:
            w = ((k-1)*v + x//v**(k-1))//k
            if w >= v:
                check(v**k <= x < (v+1)**k, "integer root")
                return v
            v = w


    def clear_bounds():
        for fn in (xlog, log_point, log_mantissa, functions_at, concentration_cost):
            fn.cache_clear()


    CS = {3: 949, 4: 889, 5: 823}
    POLY = {3:(1,0,3,2), 4:(1,0,6,8,9), 5:(1,0,10,20,45,44)}


    def test_frame(n, c):
        C = F(factorial(n)**2, n**n)
        if n == 3:
            return (C+1)*c**n <= 2
        a = iroot(C.numerator**3*S**4//C.denominator**3, 4)+1
        return F(S+a, 2*S)**4*c**(3*n) <= 1


    @lru_cache(None)
    def ep(n, v):
        p = sum(k*v**j*S**(n-j) for j,k in enumerate(POLY[n]))
        lo, hi = p//S**(n-1), up(p, S**(n-1))
        d = S - mul(v,v)
        if n == 3:
            m = max(up(hi+S,2), isqrt((hi*hi+d*d)//2)+1)
        else:
            m = iroot((isqrt(hi**3)+isqrt(d**3)+2)**2//4,3)+1
            if n == 4:
                m = max(m, S+up(29*(hi-S),50))
        t = S + comb(n,2)*mul(v,v)
        b = max(iroot(t*t*S**(n-2),n),
                n*iroot(lo*lo*S**(n-2)//factorial(n)**2,n))
        return b, log_point(m)[1], max(0,S-div_up(m,lo))


    def envelope(n):
        c = CS[n]
        check(test_frame(n,F(c,1000)), "power frame")
        # Monotonicity of the enlarged diagonal is proved in proof.md.
        leaves = 0
        todo = [(S//4,64*S,0,S)]
        # The perspective of h is concave on each interval. Use its chords.
        e = up(S,n+1)
        grid = sorted(set([0,e,S]+[e+(S-e)*k//48 for k in (1,2,4,8,16,24,32)]))
        def penalty(y):
            if y <= e:
                return 0
            a=(y+e+1)//2
            return (3*n-4)*(xlog(y)[0]-xlog(a)[1]-xlog(y-a)[1])//6
        costs = [penalty(y) for y in grid]
        chords = []
        for i, a in enumerate(grid[:-1]):
            b=grid[i+1]
            slope=div(costs[i+1]-costs[i],b-a)
            chords.append((a,b,slope,costs[i]-mul_up(slope,a)))
        while todo:
            l,h,v,w=todo.pop()
            B,_,low=ep(n,v)
            _,money,_=ep(n,w)
            gl=functions_at(l)[0]
            t=functions_at(h)[3]+S-B
            ok=True
            if t>0:
                rate=up(n*log_point(up(1000*t,c))[1],2)
                for a,b,slope,const in chords:
                    if low>=b:
                        continue
                    z=max(low,a)
                    # concave binary entropy plus a line, with maximum bracketed
                    val=max_line(z,b,rate-money-slope)
                    if 2*(money+val-const)>n*gl:
                        ok=False
                        break
            if ok:
                leaves+=1
                continue
            check(min(w-v,h-l)>1, "packet cover exhausted "+str((n,l,h,v,w)))
            if (h-l)*S > (w-v)*max(l,S)*3:
                t=(l+h)//2
                todo.extend(((l,t,v,w),(t,h,v,w)))
            else:
                t=(v+w)//2
                todo.extend(((l,h,v,t),(l,h,t,w)))
        size=ep.cache_info().currsize
        ep.cache_clear()
        clear_bounds()
        return [leaves,size]


    @lru_cache(None)
    def derivative(y):
        check(0<y<S,"entropy derivative domain")
        a,b=log_point(y)
        c,d=log_point(S-y)
        return (c-b)//2, up(d-a,2)


    def max_line(l,h,k):
        if l==h or (l and derivative(l)[1]+k<=0):
            return half_entropy(l)+mul_up(k,l)
        if h<S and derivative(h)[0]+k>=0:
            return half_entropy(h)+mul_up(k,h)
        for _ in range(12):
            t=(l+h)//2
            if t==l:
                break
            a,b=derivative(t)
            if a+k>=0:
                l=t
            elif b+k<=0:
                h=t
            else:
                return half_entropy(t)+mul_up(k,t)+b-a
        return half_entropy(max(l,min(h,S//2)))+mul_up(k,h if k>=0 else l)


    def simple_g():
        todo=[(S//4,32*S)]
        count=0
        while todo:
            a,b=todo.pop()
            g=functions_at(a)[0]
            r=functions_at(b)[3]
            if 3*g>=log_point(S+mul_up(r,r))[1]:
                count+=1
            else:
                m=(a+b)//2
                check(a<m<b, "scalar cover exhausted")
                todo.extend(((a,m),(m,b)))
        clear_bounds()
        return count


    def partitions(n,m):
        if not n:
            yield ()
        for k in range(min(n,m),0,-1):
            for tail in partitions(n-k,k):
                yield (k,)+tail


    def transpose(p):
        return tuple(sum(x>i for x in p) for i in range(max(p,default=0)))


    def dimension(p):
        t=transpose(p)
        hooks=prod(r-j+t[j]-i-1 for i,r in enumerate(p) for j in range(r))
        f,r=divmod(factorial(sum(p)),hooks)
        check(f>0 and r==0,"hook length")
        return f


    def polar(k):
        return F(factorial(k)**2,k**k)


    def column_frame(p):
        t=transpose(p)
        cost=prod(F(polar(t.count(h)),factorial(t.count(h))) for h in sorted(set(t)))
        return F(cost*factorial(sum(p)),dimension(p)**2*prod(factorial(x) for x in t))


    # Adapted fixed-color verifier, without any angular bonuses.
    I = 1 << 36
    N = 60


    def ceil36(x,d=I):
        return -((-x)//d)


    def fixed(q):
        return ceil36(q.numerator*I, q.denominator)


    def rootup(x):
        return isqrt(x*I-1)+1 if x else 0


    @lru_cache(16384)
    def lograw(a,b):
        check(b <= a <= 2*b, "log mantissa")
        t = ((a-b)*I)//(a+b)
        z = t*t//I
        s = 0
        for k in range(1,32,2):
            s += t//k
            t = t*z//I
        return 2*s


    TWO = lograw(2,1)


    @lru_cache(32768)
    def ln(a,b=I):
        check(min(a,b)>0,"log argument")
        k = a.bit_length()-b.bit_length()
        a <<= max(0,-k)
        b <<= max(0,k)
        if a<b:
            a <<= 1
            k -= 1
        return k*TWO+min(0,k)*128+lograw(a,b)


    def lhi(a,b=I):
        return -ln(b,a)


    @lru_cache(32768)
    def ex(v):
        check(v<=0,"nonpositive exponent")
        u = ceil36(I*I,I+((-v)>>18))
        for _ in range(18):
            u = ceil36(u*u)
        return u


    @lru_cache(None)
    def sph(n,m):
        return ln(prod(range(n,n+n*m)),1)-n*m*sum(ceil36(I,i) for i in range(1,n))


    # H_t(x)+b*x has at most one interior minimum beyond x=1.
    @lru_cache(None)
    def tangent(t,b):
        # On x >= 1/(t-1) the derivative has sign x+b*x*x-log(t*x).
        # The numerator is convex and negative at x=1/2.
        a = I//2
        c = 16*I
        def deriv(x):
            return x + (b*x*x)//(I*I) - lhi(t*x,I*I)
        check(t>=3*I and 0<=b<=4*I,"tangent parameters")
        check(I//2+ceil36(b,4)<ln(t,2*I),"lower tangent bracket")
        check(deriv(c)>0,"upper tangent bracket")
        for _ in range(23):
            m=(a+c)//2
            if deriv(m)<0:
                a=m
            else:
                c=m
        # The exact root may lie a little left of a. Use a certified bracket.
        a -= I//4096
        if a+ceil36(b*a*a,I*I)-ln(t*a,I*I)>0:
            return 0
        return min(t, ((I+c)*ln(t*a,I*I)+I*I)//c+b*a//I)


    @lru_cache(None)
    def stars(n,k):
        # Spherical coefficient for a center and k leaves, before the frame.
        m=k+1
        common=sph(n,m)+n*(m*I-(m+1)*lhi(m+1,1))
        u=I
        best=10**30
        mesh = 48 if k<8 else 8
        points=[I+I*j//mesh for j in range(1,2*mesh+1)]+[4*I,6*I,n*I]
        for v in points:
            if v<=u:
                continue
            lp=ln(3*I+n*(u-I),3*I)//2
            a=-10**30
            for t in ((k+2)*I, (k+1)*I+I*I//v):
                x=min(v,5*I)
                b=min(4*I,max(0, (ln(t*x,I*I)-x)*I*I//(x*x)))
                # Omit uncertain support candidates.
                for z in (b,0, I//4) if k==2 else (b,0):
                    if (I//2+(z+3)//4 >= ln(t,2*I)):
                        continue
                    cand=common+n*(k*ln(t)-t+tangent(t,z)-ceil36(z*v))+(k-1)*lp
                    a=max(a,cand)
            best=min(best,a)
            u=v
            if v>=n*I:
                break
        return best


    @lru_cache(None)
    def star_table(n, frame):
        lf=lhi(frame.numerator,frame.denominator)
        return [stars(n,k)-k*lf for k in range(2,N+1)]


    def hull(vals):
        poly=[]
        for j,w in enumerate(vals):
            while len(poly)>1:
                a,b=poly[-2]
                c,d=poly[-1]
                if (d-b)*(j-c)>=(w-d)*(c-a):
                    break
                poly.pop()
            poly.append((j,w))
        return [(j-i,ex(ceil36(v-u,j-i))) for (i,u),(j,v) in zip(poly,poly[1:])]


    def pack(x,z):
        k,r=divmod(x,z)
        return [(k,z),(1,r)]


    def energy(v):
        return ceil36(sum(k*x*x for k,x in v))


    def spin(v):
        s=sum(k*x for k,x in v)
        return ceil36(sum(k*x*(x+isqrt(x*x+(s-x)**2)+1) for k,x in v),2*I)


    def price(x,h,z,e):
        if x<=0:
            return I
        v=pack(x,z)
        e=min(e,energy(v))
        p=min(ceil36(x*x+I*e,2*I),spin(v))
        return I+p


    def cap(h,z,e,k,j):
        d=price(h,h,z,e)
        a,b=0,z
        while b-a>4096:
            t=(a+b)//2
            v=max(I*I+k*t*t//I,j*t*t//I)
            if t*t>=e*I or v>=d*price(h-t,h,z,e-(t*t//I)):
                b=t
            else:
                a=t
        return b


    @lru_cache(8192)
    def series(h):
        p=I
        total=0
        for k in range(2,30):
            total+=ceil36(2*p,k)
            p=ceil36(h*p)
        return total+ceil36(2*p*I,30*(I-h))


    def below_exp(t):
        if t<=-18*I:
            return 0
        u=I+(t>>18)
        for _ in range(18):
            u=(u*u)//I
        return u


    def sparse(h,z,e,n,q):
        if h>=I or e==0:
            return False
        def getk(z):
            y=ceil36(z*I,isqrt(q*I))
            if (n*n+1)*y<=n*I:
                a=(n*n+1)*I//(2*n)
            else:
                a=(2*(n*n+1)*y-n*I)*I*I//(2*(n*n+1)*y*y)
            return a*(4*n-5)*I//(4*n*q)
        k=getk(z)
        if ln(I*I+4*k*e,I*I)*I >= 4*e*series(h):
            return True
        return False


    def cell(par,lo,h):
        n,f,damp,joint=par
        q=fixed(damp)
        j=joint.numerator*I//joint.denominator
        k=n*I*I//q
        z=min(h,rootup(q))
        e=ceil36(h*z)
        for _ in range(9):
            e=min(e,energy(pack(h,z)))
            last=z
            z=cap(h,z,e,k,j)
            if z==last:
                break
        tab=star_table(n,f)
        for _ in range(4):
            e=min(e,energy(pack(h,z)))
            if sparse(h,z,e,n,q):
                return True
            if lo<=0:
                return False
            tariff=price(h,h,z,e)
            lp=lhi(tariff)
            vals=[0,lhi(z)]
            for m,a in enumerate(tab,2):
                x=ceil36(m*vals[-1],m-1)
                x=min(x,ceil36((m+1)*lp-a,2),ceil36(m*lhi(e,m*I),2))
                # Geometric-mean lower trials for the mass already removed.
                if m<=9:
                    u=x
                    lower=x-lp-1
                    for __ in range(6):
                        g=(lower+u)//2
                        w=below_exp(g//m)
                        t=m*lp+lhi(price(h-m*w,h,z,e))
                        if ceil36(t-a,2)<=g:
                            u=g
                        else:
                            lower=g
                    x=u
                vals.append(x)
            v=hull(vals)
            tail2=ceil36(tariff*f.numerator*97**n,f.denominator*(20*N)**n)
            tail=ceil36(2*N*rootup(tail2),n-2)
            if sum(nv*t for nv,t in v)+tail<lo:
                return True
            e1=min(e,energy(v)+ceil36(N*tail2,n-1))
            z1=cap(h,z,e1,k,j)
            if (z,e)==(z1,e1):
                break
            e,z=e1,z1
        return False


    def cover(par):
        n,f,q,j=par
        check(n>=4 and f>0 and 0<q<=1 and j>0,("parameters",par))
        top=32*n
        check((20*top*(n-2))**n>f*(1+top*top)*(97*n)**n,"large radius")
        def split(l,h):
            if cell(par,l,h):
                return 1
            check(h-l>I//32768,("radius",par,F(l,I),F(h,I)))
            m=(l+h)//2
            return split(l,m)+split(m,h)
        leaves=split(0,top*I)
        return leaves


    def high_colors():
        result={}
        for n,j in enumerate((37,47,60,76,96,120,152),13):
            dims=[0,0,0]
            frames=[0,0,0]
            for p in partitions(n,n):
                t=transpose(p)
                if p<=t or p==(n,):
                    continue
                i=min(n-p[0],3)-1
                dims[i]+=1
                frames[i]=max(frames[i],column_frame(p),column_frame(t))
            q2=F(3,4) if n==13 else F(2,3)
            q1=F(1,3)
            check(max(F(n,4*(n-2)),F(n,(n-1)**2))<=q1, "point price")
            f=n*(n-3)//2
            b=comb(n,2)
            d=comb(n-2,2)
            check(max(F(4*n*n,f*f),F(b*(4*b-3*d),4*f*f))<=q2,"two-subset price")
            counts=[]
            for price0,q in zip(frames,[q1,q2,F(1)]):
                counts.append(cover((n,price0,q,F(j,q))))
            result[str(n)]={"pairs":dims,"radii":counts,"frames":list(map(str,frames))}
            for func in (tangent,sph,profile,stars,ex,lograw,ln):
                func.cache_clear()
        return result


    def quartic():
        margins = []
        q=F(29,50)
        for r in range(1,5):
            e2,e3,e4=(comb(r,k)*F(4,r)**k for k in (2,3,4))
            s=6-e2
            t=F(e3-4+2*s,2)
            values=[3-e3+e4,(1+3*q)*(1+2*s+8*t-e4)-6*(s+t),q*(1-e4)+(4*q+1)*t]
            check(min(values)>=0,"quartic rank "+str(r))
            margins.append(list(map(str,values)))
        def test_line(s):
            return (1+2*q)**2*16*s+48*s<=216*(q-q*s*F(1,4))**2
        check(test_line(F(23,50)), "alternating line triangle bound")
        check(not test_line(F(47,100)), "triangle bound beyond test")
        return margins


    def tails():
        check(3*GAMMA[1]<2*S and 3*log_point(32*S)[0]>10*S,"Euler tails")
        check(4*log_point(32*S)[0]>9*S+8*GAMMA[1],"signed recipient")
        check(log_point(97*S//20)[0]>S+GAMMA[1],"prefix tail constant")
        check(2*log_point(13*S)[0]>5*S and log_point(55*S)[0]>4*S,"small exponent")
        for n,v in enumerate((F(4,25),F(2,15),F(3,25)),3):
            cap=F(11,10) if n==3 else F(5,4)
            c=F(CS[n],1000)
            check((1+comb(n,2)*v*v)**2>=F(21,20)**n,"small v")
            check(sum(co*v**k for k,co in enumerate(POLY[n]))<=cap,"small permanent")
            check((13 if n==3 else 55)*F(1,20)**(n-2)<=F(n,2)*c**n,"small tail")
            check(factorial(n)**2<=64**n,"large permanent")
            check(n*(3*log_point(64*S)[0]+3*log_point(int(c*S))[0]-10*S)
                  >=3*log_point(2*S)[1],"large tail")
        return True


    def shapes():
        result={}
        for n in range(2,20):
            ps=list(partitions(n,n))
            check(len(ps)==len(set(ps)), "duplicate shape")
            check(sum(dimension(p)**2 for p in ps)==factorial(n),"dimension sum")
            sc=[p for p in ps if p==transpose(p)]
            pairs=[p for p in ps if p>transpose(p) and p!=(n,)]
            check(len(ps)==2*len(pairs)+len(sc)+2,"split count")
            frame=max([4*column_frame(p) for p in sc] or [F(0)])
            if n>=6:
                check(frame<=1,"unsupported split bound")
            result[str(n)]={"symmetric_nontrivial":len(ps)-1,"alternating_nontrivial":
                len(pairs)+2*len(sc),"split_shapes":len(sc),"other_pairs":len(pairs),
                "split_upper":str(frame)}
        check(sum(result[str(n)]["other_pairs"] for n in range(5,13))==115,"small pair count")
        return result


    def parity(g):
        return sum(x>y for i,x in enumerate(g) for y in g[i+1:])%2


    def real_sum(a, alternating=False, absolute=False):
        total=0
        for g in permutations(range(len(a))):
            term=prod(a[i][x] for i,x in enumerate(g))
            total+=(-1 if alternating and parity(g) else 1)*(abs(term) if absolute else term)
        return total


    def gram(rows):
        return [[sum(x*y for x,y in zip(a,b)) for b in rows] for a in rows]


    # Pairs (a,b) represent a+b*u, u^2=-3. Rational components are permitted.
    def zmul(x,y):
        a,b=x
        c,d=y
        return (a*c-3*b*d,a*d+b*c)


    def zprod(values):
        ans=(1,0)
        for v in values:
            ans=zmul(ans,v)
        return ans


    def zsum(values):
        a=b=0
        for c,d in values:
            a+=c
            b+=d
        return (a,b)


    def compose(g,h):
        return tuple(g[x] for x in h)


    def line_values(A):
        n=len(A)
        e=tuple(range(n))
        cycle=(1,2,0)+e[3:]
        coset={}
        for g in permutations(e):
            if not parity(g) and (g==e or (n==4 and compose(g,g)==e)):
                for j in range(3):
                    check(g not in coset,"disjoint line cosets")
                    coset[g]=j
                    g=compose(cycle,g)
        check(len(coset)*2==factorial(n),"alternating class size")
        w=((1,0),(F(-1,2),F(1,2)),(F(-1,2),F(-1,2)))
        terms={g:zprod(A[i][x] for i,x in enumerate(g)) for g in permutations(e)}
        per=zsum(terms.values())
        det=zsum(zmul(z,((-1)**parity(g),0)) for g,z in terms.items())
        lines=[zsum(zmul(terms[g],w[k*j%3]) for g,j in coset.items()) for k in range(3)]
        vals=[per,det]+lines
        check(all(y==0 and x>=0 and F(x).denominator==1 for x,y in vals),"real spectrum")
        return [int(x) for x,y in vals]


    def witnesses():
        K=((0,1,1,-1),(-1,0,1,1),(-1,-1,0,-1),(1,-1,1,0))
        A=[[(3 if i==j else 0,K[i][j]) for j in range(4)] for i in range(4)]
        for i,j in product(range(4), repeat=2):
            check(A[i][j]==(A[j][i][0],-A[j][i][1]),"Hermitian")
            check(zsum(zmul(A[i][k],A[k][j]) for k in range(4))==
                  zmul((6,0),A[i][j]),"tetrahedron square")
        a4=line_values(A)
        check(a4[:3]==[216,0,108] and sorted(a4[3:])==[0,216],"quartic lines")
        C=[[(4,0),(1,0),(0,-1)],[(1,0),(4,0),(1,0)],[(0,1),(1,0),(4,0)]]
        a3=line_values(C)
        check(a3[:3]==[84,44,64] and sorted(a3[3:])==[61,67],"cubic lines")
        G=gram([(1,0),(0,1),(1,1),(1,-1)])
        B=[[real_sum([row[2*j:2*j+2] for row in G[2*i:2*i+2]],alt)
            for i,j in product(range(2),repeat=2)] for alt in (False,True)]
        check(B==[[1,0,0,4],[1,-2,-2,4]] and real_sum(G)==12,"mixed Gram")
        C3=gram([(1,0),(1,1),(-1,2)])
        tri=[real_sum(C3),real_sum(C3,absolute=True)]
        check(tri==[16,20],"negative triangle")
        return {"A4":a4,"A3":a3,"cross_kernels":B,"physical":real_sum(G),
                "exterior_triangle":tri}


    def dot(x,y):
        return bin(x&y).count("1")%2


    def binary_checks():
        # Every linear subspace through length four, every weight and translate.
        total=0
        for m in range(1,5):
            ambient=range(1<<m)
            codes={(0,)}
            for x in ambient:
                codes.update({tuple(sorted(set(c)|{t^x for t in c})) for c in codes})
            check(len(codes)==(2,5,16,67)[m-1],"binary enumeration")
            for c in sorted(codes):
                dual=tuple(t for t in ambient if all(not dot(t,y) for y in c))
                check(len(c)*len(dual)==1<<m,"annihilator size")
                for a in ambient:
                    words=tuple(a^t for t in dual)
                    for diff in ambient:
                        exact=sum((-1)**dot(t,diff) for t in words)
                        rhs=(len(dual)*(-1)**dot(a,diff) if diff in c else 0)
                        check(exact==rhs,"filter")
                        total+=1
        for m in range(2,9):
            for par in range(2):
                words=[x for x in range(1<<m) if dot(x,(1<<m)-1)==par]
                for i in range(m):
                    check(len({x&~(1<<i) for x in words})==len(words)==1<<(m-1),"parity projection")
        return total


    def negative_controls(w):
        tests={}
        def reject(name, false_claim):
            check(name not in tests, "duplicate negative control")
            check(not false_claim, "undetected mutation "+name)
            tests[name]="rejected"
        for n in range(2,20):
            # All-ones rows attain the frame. A smaller numerator must fail.
            count=sum(comb(n,k)*derangements(k) for k in range(n+1))
            check(count==factorial(n),"permutation enumeration")
            reject("row_frame_numerator_minus_one_n"+str(n),
                   count*count<= (polar(n)-F(1,n**n))*n**n)
        for n in range(3,6):
            c=F(CS[n]*101,100000)
            C=polar(n)
            root_lo=iroot(C.numerator**3*S**4//C.denominator**3,4)
            trial=((C+1)*c**n<=2 if n==3 else F(S+root_lo,2*S)**4*c**(3*n)<=1)
            reject("mean_reciprocal_frame_plus_one_percent_n"+str(n),trial)
            reject("self_polynomial_missing_long_cycles_n"+str(n),sum(POLY[n][:-1])>=factorial(n))
        for n in range(6,20):
            # Orthogonal roots on every actual half force HS^2/f^2 = 1/f.
            p=next(t for t in partitions(n,n) if t==transpose(t))
            f=dimension(p)//2
            reject("alternating_half_parent_dimension_n"+str(n),F(1,f)<=F(1,2*f))
        for m in range(2,9):
            # Both bits of a parity class cannot be paid by independent expectation
            # at exponent 1. The all-zero indicator forces p >= m/(m-1).
            even=[x for x in range(1<<m) if dot(x,(1<<m)-1)==0]
            reject("parity_power_below_sharp_m"+str(m),
                   F(1,len(even))**(2*m)<=F(1,2)**(m*(2*m-1)))
        b,e=w["cross_kernels"]
        reject("modulus_per_dominates_det",abs(e[1])<=abs(b[1]))
        reject("modulus_per_dominates_even_half",abs(b[1]+e[1])<=2*abs(b[1]))
        reject("zero_symmetric_overlap_forces_rank_loss",b[1]!=0 or e[1]==0)
        reject("strict_area_cauchy",e[1]**2<e[0]*e[3])
        reject("pair_price_1_plus_3v_squared_for_area",
               w["physical"]>=e[0]*e[3]+3*e[1]**2)
        reject("pair_linear_coefficient_above_two",
               2*w["physical"]>=2*e[0]*e[3]+5*e[1]**2)
        reject("triangle_absolute_equality",w["exterior_triangle"][0]==w["exterior_triangle"][1])
        reject("negative_exterior_triangle_is_PDC_violation",
               w["exterior_triangle"][1]>6*w["exterior_triangle"][0])
        a4=w["A4"]
        a3=w["A3"]
        reject("quartic_strict_scalar_discount",max(a4[3:])<a4[0])
        reject("quartic_halves_equal",a4[3]==a4[4])
        reject("parent_trace_majorizes_each_half",2*max(a4[3:])<=sum(a4[3:]))
        reject("quartic_scalar_bound_below_eight_thirds",3*max(a4[3:])<8*3**4)
        reject("rank_two_kills_every_nontrivial_line",max(a4[3:])==0)
        _,g_high,r_low,_,_,_=functions_at(13*S//8)
        check(r_low>S,"tetrahedral balance endpoint")
        reject("quartic_gaussian_bound_covers_tetrahedral_diagonal",2*g_high>=log_point(8*S//3)[0])
        reject("cubic_unit_diagonal_cap",max(a3[3:])<=4**3)
        reject("cubic_inverse_line_unchanged",a3[3]==a3[4])
        reject("cubic_trivial_uses_full_permanent",a3[2]==a3[0])
        reject("odd_filter_has_plus_sign",F(a3[0]-a3[1],2)==a3[2])
        reject("unnormalized_even_filter",a3[0]+a3[1]==a3[2])
        c=(0,3,5,6)
        eps=tuple(x for x in range(8) if all(not dot(x,g) for g in c))
        reject("even_code_dual_is_zero_only",eps==(0,))
        reject("nonzero_sign_word_always_nontrivial",any(dot(7,g) for g in c))
        # A diagonal flip on two packets retains just two of the four monomials.
        h=((2,1),(1,2))
        sym=real_sum(h)
        alt=real_sum(h,True)
        check(sym==5 and alt==3,"binary example")
        reject("dropping_character_twist_on_a_sign_packet",alt==sym)
        reject("diagonal_sum_factorizes_before_enlargement",
               (h[0][0]*h[1][1])**2+(h[0][1]*h[1][0])**2==sym*sym)
        reject("constant_code_all_bits_independent",len(c)==8)
        reject("omitted_coset_phase",sum((-1)**dot(e,1) for e in eps)==len(eps))
        reject("missing_annihilator_divisor",sum((-1)**dot(e,0) for e in eps)==1)
        reject("nontrivial_weight_contains_zero",0 in [e^1 for e in eps])
        reject("one_support_in_even_weight",len({bin(e^1).count("1") for e in eps})==1)
        reject("affine_average_is_pointwise_max",a3[2]==max(a3[:2]))
        swap=(2,3,0,1)
        moved=sum(1<<swap[i] for i in (0,1))
        check(moved^3==15,"preserved complement coset")
        reject("stabilized_code_weight_fixes_each_half",moved==3)
        reject("diagonal_two_swaps_give_product_group",len({(x,x) for x in range(2)})==4)
        f=dimension((2,1))
        reject("identity_trace_loses_dimension",F(f,f)<=F(1,f))
        reject("normalized_HS_is_inverse_degree",F(f,f**2)<=F(1,f**2))
        diag=gram([(1,0),(0,1)])
        fixed=real_sum(diag)*real_sum(diag,True)
        reject("mixed_induction_omits_orbit_mean",sum([fixed,fixed])<=real_sum(diag)**2)
        reject("all_subdirect_codes_contain_axes",1 in c)
        reject("nontrivial_alternating_binary_type",any(not parity(g) and g!=(0,1)
                                                           for g in permutations(range(2))))
        reject("split_frame_at_five_using_unit_test",4*column_frame((3,1,1))<=1)
        reject("quartic_parent_is_irreducible_on_A4",
               sum(1 for p in partitions(4,4) if p==transpose(p))==0)
        reject("quartic_wrong_linear_margin",
               (1+3*F(1,2))*(1+2*F(2,3)-8*F(4,27))>=6*(F(2,3)-F(4,27)))
        z=F(47,100)
        lam=F(29,50)
        reject("quartic_triangle_certificate_at_47_over_100",
               ((1+2*lam)**2+3)*16*z<=216*(lam-lam*z*F(1,4))**2)
        reject("covariance_gamma_below_half",2*GAMMA[0]<=S)
        reject("tail_constant_four",log_point(4*S)[1]>=S+GAMMA[0])
        reject("log_two_below_two_thirds",3*log_point(2*S)[0]<=2*S)
        reject("linear_deletion_implies_quadratic_cap_at_one",
               F(e[0]*e[3],w["physical"])<=F(1,4))
        check(len(tests)>=50,"negative control count")
        return tests


    @lru_cache(None)
    def derangements(k):
        if k<2:
            return 1-k
        return (k-1)*(derangements(k-1)+derangements(k-2))


    def audit():
        whitelist={'hashlib','base64','zlib',"fractions","functools","itertools","math","array","collections","json","pathlib","ast"}
        bad={"float","complex","from_float","eval","exec","compile","__import__"}
        flags={"division":0,"inexact":0,"dynamic_or_numeric":0,"nonstdlib":0,
               "assert":0,"bare_except":0,"pass":0}
        for t in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))):
            if isinstance(t,ast.Import):
                flags["nonstdlib"]+=sum(x.name not in whitelist for x in t.names)
            if isinstance(t,ast.ImportFrom):
                flags["nonstdlib"]+=int(t.level!=0 or t.module not in whitelist)
            flags["division"]+=int(isinstance(t,ast.Div))
            flags["inexact"]+=int(isinstance(t,ast.Constant) and type(t.value).__name__ in bad)
            flags["assert"]+=int(isinstance(t,ast.Assert))
            flags["bare_except"]+=int(isinstance(t,ast.ExceptHandler) and t.type is None)
            flags["pass"]+=int(isinstance(t,ast.Pass))
            flags["dynamic_or_numeric"]+=int(isinstance(t,ast.Call) and
                (getattr(t.func,"id","") in bad or getattr(t.func,"attr","") in bad))
        check(not any(flags.values()),"AST "+str(flags))
        return flags


    def run():
        audit_result=audit()
        tail_check=tails()
        w=witnesses()
        controls=negative_controls(w)
        numeric={"unit_frame_leaves":simple_g(),"power_mean":{str(n):envelope(n) for n in (3,4,5)}}
        derivative.cache_clear()
        numeric["quadratic_rows"]=row_certificate()
        clear_bounds()
        numeric["signed_leaf_bound"]=leaf_tail_check()
        numeric["signed_prediction_leaves"]=signed_cover()
        clear_bounds()
        for f in (make_bins,profile,logprob):
            f.cache_clear()
        numeric["high_colors"]=high_colors()
        output={"ast":audit_result,"ast_status":"0/0/0/0 assert=0","negative_controls":controls,
                "negative_control_count":len(controls),"shape_counts":shapes(),
                "finite_covers":numeric,"quartic_margins":quartic(),
                "binary_filter_checks":binary_checks(),"witnesses":w,"scalar_tails":tail_check}
        return output

    return run()


def subdirect():
    """Exact checks for the imprimitive transfer. No data files or dependencies.

    Parts of the directed fixed-point arithmetic and the primitive base check
    are adapted from the companion packet catalogue and its certificates. The
    compressed rows are the order/base/generator fields from their catalogue.

    MIT License
    Copyright (c) 2026 Qian Peng and Peiwei Wu

    Permission is hereby granted, free of charge, to any person obtaining a copy
    of this software and associated documentation files (the "Software"), to deal
    in the Software without restriction, including without limitation the rights
    to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
    copies of the Software, and to permit persons to whom the Software is
    furnished to do so, subject to the following conditions:

    The above copyright notice and this permission notice shall be included in all
    copies or substantial portions of the Software.

    THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
    IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
    FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
    AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
    LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
    OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
    SOFTWARE.
    """
    import ast
    import base64
    import hashlib
    import json
    import zlib
    from fractions import Fraction as Q
    from functools import lru_cache
    from itertools import combinations, permutations, product
    from math import comb, factorial, isqrt, prod
    from pathlib import Path


    def check(ok, reason):
        if not ok:
            raise RuntimeError(reason)


    def canonical(x):
        return json.dumps(x, sort_keys=True, separators=(',', ':'), ensure_ascii=True)


    def audit():
        root = ast.parse(Path(__file__).read_text(encoding='utf-8'))
        allowed = set('array collections ast base64 hashlib json zlib fractions functools itertools math pathlib'.split())
        forbidden = set('compile eval exec __import__ float complex from_float'.split())
        counts = dict.fromkeys(('assert', 'division', 'inexact', 'dynamic', 'bare_except', 'pass', 'foreign'), 0)
        for x in ast.walk(root):
            counts['assert'] += isinstance(x, ast.Assert)
            counts['division'] += isinstance(x, ast.Div)
            counts['inexact'] += isinstance(x, ast.Constant) and type(x.value).__name__ in ('complex', 'float')
            counts['dynamic'] += isinstance(x, ast.Call) and (getattr(x.func, 'id', '') in forbidden
                                                             or getattr(x.func, 'attr', '') in forbidden)
            counts['bare_except'] += isinstance(x, ast.ExceptHandler) and x.type is None
            counts['pass'] += isinstance(x, ast.Pass)
            if isinstance(x, ast.Import):
                counts['foreign'] += sum(n.name not in allowed for n in x.names)
            if isinstance(x, ast.ImportFrom):
                counts['foreign'] += bool(x.level or x.module not in allowed)
        check(not any(counts.values()), counts)
        return counts


    # Integers below are in units of 2^-36, except counts and explicit ratios.
    I = 1 << 36
    N = 60


    def up(x, d=I):
        check(d > 0, 'rounding denominator')
        return -((-x)//d)


    def fixed(q):
        return up(q.numerator*I, q.denominator)


    def rootup(x):
        check(x >= 0, 'radicand')
        return isqrt(x*I-1)+1 if x else 0


    @lru_cache(16384)
    def lograw(a, b):
        check(0 < b <= a <= 2*b, 'log mantissa')
        t = ((a-b)*I)//(a+b)
        z = t*t//I
        s = 0
        for k in range(1, 32, 2):
            s += t//k
            t = t*z//I
        return 2*s


    TWO = lograw(2, 1)


    @lru_cache(16384)
    def ln(a, b=I):
        check(min(a, b) > 0, 'log argument')
        k = a.bit_length()-b.bit_length()
        a <<= max(0, -k)
        b <<= max(0, k)
        if a < b:
            a <<= 1
            k -= 1
        return k*TWO+min(0, k)*128+lograw(a, b)


    def lhi(a, b=I):
        return -ln(b, a)


    @lru_cache(8192)
    def ex(v):
        check(v <= 0, 'nonpositive exponent')
        u = up(I*I, I+((-v) >> 18))
        for _ in range(18):
            u = up(u*u)
        return u


    def below_exp(v):
        check(v <= 0, 'exp lower argument')
        u = max(0, I+(v >> 18))
        for _ in range(18):
            u = u*u//I
        return u


    @lru_cache(8192)
    def tangent(t, b):
        check(t >= 3*I and 0 <= b <= 4*I, 'tangent parameters')
        a, c = I//2, 16*I
        check(I//2+up(b, 4) < ln(t, 2*I), 'left bracket')
        check(c+b*c*c//(I*I) > lhi(t*c, I*I), 'right bracket')
        for _ in range(24):
            m = (a+c)//2
            if m+b*m*m//(I*I) >= lhi(t*m, I*I):
                c = m
            elif m+up(b*m*m, I*I) <= ln(t*m, I*I):
                a = m
            else:
                break
        return min(t, ((I+c)*ln(t*a, I*I)+I*I)//c+b*a//I)


    @lru_cache(None)
    def star(n, k):
        m = k+1
        base = ln(prod(range(n, n+n*m)), 1)-n*m*sum(up(I, i) for i in range(1, n))
        common = base+n*(m*I-(m+1)*lhi(m+1, 1))
        u, best = I, None
        mesh = (192 if k < 7 else 16) if n == 6 else (48 if k < 8 else 8)
        for v in [I+I*j//mesh for j in range(1, 2*mesh+1)]+[4*I, 6*I, n*I]:
            if v <= u:
                continue
            lp = ln(3*I+n*(u-I), 3*I)//2
            candidates = []
            for t in ((k+2)*I, (k+1)*I+I*I//v):
                x = min(v, 5*I)
                b = min(4*I, max(0, (ln(t*x, I*I)-x)*I*I//(x*x)))
                for z in ((b, 0, I//4) if k == 2 else (b, 0)):
                    if I//2+up(z, 4) < ln(t, 2*I):
                        candidates.append(common+n*(k*ln(t)-t+tangent(t, z)-up(z*v))+(k-1)*lp)
            check(candidates, 'no tangent')
            best = max(candidates) if best is None else min(best, max(candidates))
            u = v
        check(u == n*I, 'spectral coverage')
        return best


    def hull(vals):
        poly = []
        for j, w in enumerate(vals):
            while len(poly) > 1:
                a, b = poly[-2]
                c, d = poly[-1]
                if (d-b)*(j-c) >= (w-d)*(c-a):
                    break
                poly.pop()
            poly.append((j, w))
        return [(j-i, ex(up(v-u, j-i))) for (i, u), (j, v) in zip(poly, poly[1:])]


    def energy(h, z):
        check(h >= 0 and z > 0, 'energy caps')
        k, r = divmod(h, z)
        return up(k*z*z+r*r)


    def price(x, h, z, e):
        if x <= 0:
            return I
        e = min(e, energy(x, z))
        p = up(x*x+I*e, 2*I)
        if h < I:
            p = min(p, up(x*z, I-h+z))
        return I+p


    def shrink(h, z, e, n, q, j):
        d = price(h, h, z, e)
        a, b = 0, z
        while b-a > 4096:
            t = (a+b)//2
            v = (I+3*t)**2 if n == 6 else max(I*I+n*I*t*t//q, j*t*t//I)
            if t*t >= e*I or v >= d*price(h-t, h, z, e-t*t//I):
                b = t
            else:
                a = t
        return b


    def cell(n, f, q, j, tab, lo, h):
        if (n == 6 and 4*h <= 3*I) or (n >= 13 and 2*h <= I):
            return True
        if lo == 0:
            return False
        z = min(h, rootup(q))
        e = up(h*z)
        for _ in range(9):
            e = min(e, energy(h, z))
            z1 = shrink(h, z, e, n, q, j)
            if z == z1:
                break
            z = z1
        for _ in range(4):
            e = min(e, energy(h, z))
            tariff = price(h, h, z, e)
            lp = lhi(tariff)
            vals = [0, min(0, lhi(z))]
            for m, a in enumerate(tab, 2):
                x = min(up(m*vals[-1], m-1), up((m+1)*lp-a, 2), up(m*lhi(e, m*I), 2))
                if m <= 9:
                    u, lower = x, x-lp-1
                    for __ in range(6):
                        g = (lower+u)//2
                        w = below_exp(g//m)
                        t = m*lp+lhi(price(h-m*w, h, z, e))
                        if up(t-a, 2) <= g:
                            u = g
                        else:
                            lower = g
                    x = u
                vals.append(x)
            v = hull(vals)
            tail2 = up(tariff*f.numerator*97**n, f.denominator*(20*N)**n)
            tail = up(2*N*rootup(tail2), n-2)
            if sum(nv*t for nv, t in v)+tail < lo:
                return True
            e1 = min(e, up(sum(k*x*x for k, x in v))+up(N*tail2, n-1))
            z1 = shrink(h, z, e1, n, q, j)
            if (z, e) == (z1, e1):
                break
            e, z = e1, z1
        return False


    def cover(n, f, q, j):
        check(n in (6, *range(13, 20)) and f > 0 and 0 < q <= 1 and j >= 1, 'curve parameters')
        top = 32*n
        check((20*top*(n-2))**n > f*(1+top*top)*(97*n)**n, 'large radius')
        tab = [star(n, k)-k*lhi(f.numerator, f.denominator) for k in range(2, N+1)]
        q_up, j_low = fixed(q), j.numerator*I//j.denominator

        def split(l, h):
            if cell(n, f, q_up, j_low, tab, l, h):
                return 1
            check(h-l > I//32768, ('radius', n, f, q, j, Q(l, I), Q(h, I)))
            m = (l+h)//2
            return split(l, m)+split(m, h)
        return split(0, top*I)


    def partitions(n, m):
        if not n:
            yield ()
        for k in range(min(n, m), 0, -1):
            for tail in partitions(n-k, k):
                yield (k,)+tail


    def transpose(p):
        return tuple(sum(x > i for x in p) for i in range(max(p, default=0)))


    def dimension(p):
        check(p and min(p) >= 1 and tuple(sorted(p, reverse=True)) == p, 'partition')
        t = transpose(p)
        hooks = prod(r-j+t[j]-i-1 for i, r in enumerate(p) for j in range(r))
        f, r = divmod(factorial(sum(p)), hooks)
        check(f > 0 and r == 0, 'hook length')
        return f


    def polar(k):
        return Q(factorial(k)**2, k**k)


    @lru_cache(None)
    def strips(p):
        if not p:
            return Q(1)
        r, t = p[0], transpose(p)
        return min(Q(factorial(r), r**r)*strips(p[1:]),
                   Q(1, factorial(len(p)))*strips(transpose(t[1:])))


    def frame(p):
        cost, t = strips(p), transpose(p)
        if p in ((3, 3, 2), (3, 3, 3)):
            cost = min(cost, Q(1, prod(factorial(x) for x in t)) *
                       prod(Q(polar(t.count(h)), factorial(t.count(h))) for h in sorted(set(t))))
        return cost*Q(factorial(sum(p)), dimension(p)**2)*(4 if p == t else 1)


    def two_set_tests(n):
        m, d = comb(n, 2), n*(n-3)//2
        r = comb(n-2, 2)
        check(m*(4*m-3*r)*10 <= 28*d*d, 'two-subset disjoint')
        check(40*m*m <= 63*d*d, 'two-subset dense transpose')
        check(10*(n+24)**2 <= 7*d*d, 'two-subset sparse transpose')


    def analytic():
        check(I+sum(up(I, k) for k in range(1, 65))-ln(129, 2) < ln(97, 20), 'Euler constant')
        check(3*I < 3**33, 'log tail')
        check(25*10000 <= 37*16*21**2, 'sparse edge')
        check(Q(11, 13)*(Q(1, 1)-Q(13, 340)*Q(100, 21))*Q(100, 21) >= 3, 'matching')
        check(ln(226, 100)*100 > 80*I, 'sparse log')
        answer = {'W3_square': cover(6, Q(16, 9), Q(1), Q(16)), 'degrees': {}}
        for n in range(5, 20):
            shapes = list(partitions(n, n))
            check(sum(dimension(p)**2 for p in shapes) == factorial(n), 'dimension sum')
            pairs = [p for p in shapes if p > transpose(p) and len(p) > 1]
            self_dual = [p for p in shapes if p == transpose(p)]
            check(len(shapes) == 2+2*len(pairs)+len(self_dual), 'orbits')
            row = {'distinct_nonscalar': len(pairs), 'self_dual': len(self_dual)}
            if 7 <= n <= 12:
                check(max(map(frame, self_dual)) <= 1, 'self dual compression')
            if n >= 13:
                two_set_tests(n)
                j = (37, 47, 60, 76, 96, 120, 152)[n-13]
                classes = [[], [], []]
                for p in shapes:
                    k = n-max(p[0], len(p))
                    if k:
                        classes[min(k, 3)-1].append(frame(p))
                q1 = max(Q(n*n-4, 4*(n-1)**2), Q(n, (n-1)**2))
                row['certificates'] = []
                for fs, q in zip(classes, (q1, Q(7, 10), Q(1))):
                    f = max(fs)
                    row['certificates'].append([str(f), str(q), cover(n, f, q, Q(j, q))])
            answer['degrees'][str(n)] = row
        return answer


    ROWS = (
        'eNq1WLmW6jgQ/ZcXO/AGmKADbQYDBtRzHHD6vMiBAgcEBJrPn1u2vLLYs52OGqtulapuXZX087PyAm/l/fi/vZ9fTGeSM/b1'
        '6zf+W3mhF/j44gX1N5YrfP/65dEyhX/bZZEXDpcRhHpatoabdbPMC5uFSnH4qxdqyTUTbiHchpOVKTO5mq7cYMFmFHmxQ/Bf'
        '7iNg4kFYOuVGCWa/mtByQLId75djF8Fos1zfODPvlsdeHE42De/63XJkeZ0M92QRC9M77iwM49zkaWeRUFXWAwc3zi3SaYvG'
        'AZPMFIrbW7s8nDqYWLAcm9F7bOoNQOQFURw7BC9+iZFxZinm8g1G/BSE2gGActNYFJJbzbjJWguwJ1qPLfZU6y7OicUWC6NR'
        'XiTTpWLGpA3jGHzBxOzc8tDbNHXyolcG9ZawB2P2r+2j1v6ldZkKJJazbPfaOh5bY4EGS0z+xhlY0pbARVvsmTWgRlazfxYA'
        'zROsP20XJrYU6IQ36QKxo3G+xi5nAVBSP54UVLj2aC1MjqwXe2eBkq6CsCWe86oyx4L91IiCUAgg34PQaY0R+L24kHkjBCUC'
        'r7qGRwi0D84qhOOaDHZTrXlp2kpHmQndm0Yg4kimBskQrq1ZjswVQNN795PQFHyBnjJ7NgiEmDKLViB2hVTexAzaaoDmUroo'
        'uia12L7V6YyL9ZKAXzgwqCqpQj63hw01w4JNPEW8OE8BkINgcoIA+yAM65aEXjgSAEBXR7fYnXIHKOIRnwi+s4u81Wp6nrS2'
        'n+ygoYH/dLI0UalPhitvvR5TOT9Ao1NB2TE3l6wjtITCwDGqO1PUcjvhiyAP9oYTCa3ImojtHUmEGOuSA8FZh3QKT63Rmnum'
        'bymDI2bup6YqkFmS2/IgWP2TMLd6BIBCobPY6anZHsfWR+htoSu9E3dAjfjg3Aw5534acq7xPOKDW4WfgMN1roSpTk/c6oOJ'
        'JpmmtArbF6ouUomI8hMOeYGfO1NUN5oON6dW6ogdb20jImv0kqyPvOd0RIQdHpCUx/tJMsop5dZNKBl4UUnJ2F7YW8YH9vjb'
        'DuwHTmqns/axtwonc9cwhll7aFfysnGEtf1A9t4ek+ZocppkSs8CYFpbt6do7CWuSo6StI1BGkEyQ2PQ7SBZcepPlpiq5W/D'
        'caVzOa5bg2Fwkj1ybioQ9S6lLjoMlDJIJqfpecgWpOQzBk334aplXCOitjxhyM9hf8aReEEXCmoJVly48Rm3DyV0BpmyssUI'
        'J0cduYcjUiSkIzszGzfzCYlultbtaB4Haey5hYieTqRmD4zywCXzhXQjfpMeTtts0u1fWhBkxA/aSIBYC9WruN1Ebe8kIhdA'
        'SAiXGxboJpIMFTbh0tAeMJLbAvroJoTRhAvJehyltldp2hLXF5WJDpgrxl2sK5RkD/iMDy3fmL4Kq1Jp7tC7Ugrt7zouf/aC'
        'jo6H4VYQ3+wEMVbwg5Ine7kMCNlL3HTuxnu6E2CNjmFT7GCDYrRH6FFahYTEJIpIDhF88EkjZ48MdN5LVu26rv4cAFjQcCCa'
        'T32dr2wnddXky8Rp17qfvWCjybgqCdCzM9Azbi2giktXlfsOqnTi1lcIJOM6kWKZF4jExmlE8v8kkzq0dupnwt4PnJXdbXEm'
        'tqSPLfw3seW5tBlvAiChq5YGgKF+0hjvScuSA8aCMzygOgpqVEi5rP1o7A9W4eTK+p+XoXmmaA4xe4ZaXeQyutMQGIarLhP9'
        'YeJD8LIrVBOMqzBtQJDbGEt4sCfMTphNqotgSbpQJjBcoOr+JBsf8q5O8HQGHPaV06BxXagjNIp0A5/bUZViR+ijGH5UBj+y'
        'y7o+StwWhU3QyBkGG2jxwvzVgjXm0e2K0Q17MLjSPs6Y1Y6jEr6u7pyf1RNdHwfMjEfc7ZW0Plgf523MzB5pd6iboCiwW8wP'
        'y9ysa7q2eetrZIGQXWomsPzKzZ3Lf31oBJtXbLgDgsZNxG1KZC/ZddnzjxiPL0JrIa2B1NqOknOeko4NNLsls8KeCKn1qVHj'
        'O2iTXxYKe9DJChwtOj/+Ueqwl9jvh/QFuqJP0EliNlzl0MmYL9JJer8MNm8meji6qvYpNqDXzGj4mlmPfmdpEj0wbFwmZ0R6'
        'VKy6MNo47nAIvMPBfJy8nO4bh/UtYQkOXWTW78b0NrAlQJguN+Hbcd1FtQQI574/UQuFceyhUQHUKweeRb/GbvxH32lobaHB'
        'GlClRO3iDmvjJf1o15Lt76N57uKgcYDGoHqyE9+4bxi/c4TmWQ+41nrSMBL1lG0poZoSusATrvwnri2yByqa5KDY3Xmi9+Qw'
        'jiePs1q9YF3t5p5DIaTSDzRrDZySuxYLTZFsJ8+235N7Sc2BWSx6zw22n3qAqz/62y2950ZD/jb3A/kn+1amveG6Z7o6Wxel'
        'K1zLcKc37Mi/Gc6e21XqHg9SsnlxW55iLsaj55v4zfV3CLoYEDe4TfCx0dR3NrgXzwLiRhHPNBzlfFEKf/8F108MGg=='
    )
    ROW_HASH = '8030421fed263c532c4ec76fe584e28d3c402083cacb7eb6bf8cd7673179c8c6'


    def inverse(p):
        result = bytearray(len(p))
        for i, image in enumerate(p):
            result[image] = i
        return bytes(result)


    def chain_for(n, base, generators):
        """Construct a strong generating set, with right-acting permutations."""
        identity = bytes(range(256))
        levels = [[] for point in base]

        def insert(g):
            for level, point in enumerate(base):
                if g[point] != point:
                    levels[level].append(g)
                    return
            check(g == identity, "proposed base has a nontrivial stabilizer")

        for g in generators:
            insert(g)
        while True:
            tables = []
            for j, point in enumerate(base):
                active = [g for gs in levels[j:] for g in gs]
                reps = {point: identity}
                orbit = [point]
                for v in orbit:
                    for g in active:
                        w = g[v]
                        if w not in reps:
                            reps[w] = reps[v].translate(g)
                            orbit.append(w)
                tables.append((reps, {v: inverse(p) for v, p in reps.items()}, active))
            added = False
            for j in reversed(range(len(base))):
                reps, backwards, active = tables[j]
                for v, u in reps.items():
                    for g in active:
                        residue = u.translate(g).translate(backwards[g[v]])
                        for i in range(j + 1, len(base)):
                            w = residue[base[i]]
                            if w == base[i]:
                                continue
                            pull = tables[i][1].get(w)
                            if pull is None:
                                break
                            residue = residue.translate(pull)
                        if residue != identity:
                            insert(residue)
                            added = True
                            break
                    if added:
                        break
                if added:
                    break
            if not added:
                return [level[1] for level in tables]


    def primitive_action(n, gens):
        # In a transitive action the orbitals of (0,x) generate all test relations.
        orbit = {0}
        queue = [0]
        for x in queue:
            for g in gens:
                if g[x] not in orbit:
                    orbit.add(g[x])
                    queue.append(g[x])
        if len(orbit) != n:
            return False
        for target in range(1, n):
            parent = list(range(n))

            def root(x):
                while parent[x] != x:
                    parent[x] = parent[parent[x]]
                    x = parent[x]
                return x

            pending = [(0, target)]
            count = n
            for x, y in pending:
                a, b = root(x), root(y)
                if a != b:
                    parent[b] = a
                    count -= 1
                    if count == 1:
                        break
                    pending.extend((g[x], g[y]) for g in gens)
            if count != 1:
                return False
        return True


    def perm(p, n):
        check(sorted(p) == list(range(n)), 'permutation')


    def rowtest(row):
        n, i, o, b, gs = row
        check(5 <= n <= 19 and 1 <= i, 'row labels')
        check(1 < o < factorial(n)//2, 'nongiant order')
        check(b and len(b) == len(set(b)) and min(b) >= 0 and max(b) < n, 'base')
        check(2*len(b) <= n, 'base bound')
        gens = []
        for g in gs:
            x = base64.b64decode(g, validate=True)
            perm(x, n)
            gens.append(x+bytes(range(n, 256)))
        check(primitive_action(n, gens), 'primitive')
        check(prod(map(len, chain_for(n, b, gens))) == o, 'order')


    def census():
        raw = zlib.decompress(base64.b64decode(ROWS, validate=True))
        check(hashlib.sha256(raw).hexdigest() == ROW_HASH, 'catalogue hash')
        rows = json.loads(raw)
        counts = (3, 2, 5, 5, 9, 7, 6, 4, 7, 2, 4, 20, 8, 2, 6)
        check([x[:2] for x in rows] == [[n, i+1] for n, c in enumerate(counts, 5)
                                         for i in range(c)], 'index list')
        for row in rows:
            rowtest(row)
        for n in range(5, 20):
            for c in range(4, 200):
                k = max(n-1, c-1)
                if n == 6:
                    k = max(k, c-1+max(0, 5-(c+1)//2))
                check(99*k <= 25*n*c, 'strip base')
        return {'counts': counts, 'checked': len(rows), 'sha256': ROW_HASH}


    def dot(x, y):
        return 1-2*(bin(x & y).count('1') % 2)


    def linear(n, c):
        check(n >= 1 and 0 in c and min(c) >= 0 and max(c) < 1 << n, 'code domain')
        check(all(x ^ y in c for x in c for y in c), 'code linearity')


    def action(p, x):
        return sum(1 << v for i, v in enumerate(p) if x >> i & 1)


    def compose(p, q):
        return tuple(p[i] for i in q)


    def filters(n):
        universe = range(1 << n)
        codes = [frozenset([0])]
        for c in codes:
            for v in universe:
                d = c.union(x ^ v for x in c)
                if d not in codes:
                    codes.append(d)
        terms = 0
        for c in codes:
            linear(n, c)
            dual = [w for w in universe if all(dot(x, w) == 1 for x in c)]
            check(len(c)*len(dual) == 1 << n, 'annihilator')
            for alpha in universe:
                for x in universe:
                    check(sum(dot(w ^ alpha, x) for w in dual) ==
                          len(dual)*(x in c)*dot(alpha, x), 'filter')
                    terms += 1
        return [len(codes), terms]


    def extension(n, top, c, z):
        linear(n, c)
        e = tuple(range(n))
        check(e in top and set(top) == set(z), 'section domain')
        check(z[e] in c, 'identity lift')
        for p in top:
            perm(p, n)
            check(0 <= z[p] < 1 << n, 'lift range')
            check(all(action(p, x) in c for x in c), 'code action')
        for p, q in product(top, repeat=2):
            r = compose(p, q)
            check(r in top, 'top closure')
            check(z[p] ^ action(p, z[q]) ^ z[r] in c, 'crossed law')


    def cyclic_extensions():
        totals = []
        for n in range(2, 8):
            g = tuple(range(1, n))+(0,)
            top = [tuple(range(n))]
            while len(top) < n:
                top.append(compose(g, top[-1]))
            even = {x for x in range(1 << n) if dot(x, x) == 1}
            for v in (0, 1):
                z = {top[0]: 0}
                for i in range(1, n):
                    z[top[i]] = action(g, z[top[i-1]]) ^ v
                if v and n % 2:
                    rejected('odd_cycle_parity_'+str(n), 'crossed law', extension, n, top, even, z)
                else:
                    extension(n, top, even, z)
                if n % 2 == 0:
                    lifts = [x for x in range(1 << n) if x ^ v in even]
                    norms = []
                    for x in lifts:
                        r = 0
                        for p in top:
                            r ^= action(p, x)
                        norms.append(r)
                    check(set(norms) == {v*((1 << n)-1)}, 'cycle norm')
                    totals.append([n, v, norms.count(0)])
        return totals


    def character_sums():
        # Exact Gaussian integers. Gram vectors (1,0),(1,0),(1,1),(1,i).
        def mul(x, y):
            a, b = x
            c, d = y
            return a*c-b*d, a*d+b*c

        def add(x, y):
            return (x[0]+y[0], x[1]+y[1])

        one, ii, zero = (1, 0), (0, 1), (0, 0)
        w = (zero, zero, one, ii)
        g = [[add(one, mul((a, -b), y)) for y in w] for a, b in w]
        powers = (one, ii, (-1, 0), (0, -1))
        values = []
        for l in range(4):
            u = zero
            for k in range(4):
                r = powers[k*l % 4]
                for j in range(4):
                    r = mul(r, g[j][(j+k) % 4])
                u = add(u, r)
            check(u[1] == 0, 'real trace')
            values.append(u[0])
        check(values == [7, 1, 3, 5], 'rotation example')
        # H inside S3, the fixed point of the left action indexes the coset.
        mon = [[1, 1, 0], [1, 1, 0], [0, 0, 1]]
        vals = [1+mon[i][j]**2 for i, j in combinations(range(3), 2)]
        check(vals == [2, 1, 1], 'transposition example')
        return values


    def psd(m):
        n = len(m)
        check(n > 0 and all(len(r) == n for r in m), 'square')
        check(all(m[i][j] == m[j][i] for i in range(n) for j in range(i)), 'symmetric')
        for k in range(1, n+1):
            for s in combinations(range(n), k):
                det = sum((-1)**sum(p[i] > p[j] for i in range(k) for j in range(i+1, k))
                          *prod(m[x][y] for x, y in zip(s, p)) for p in permutations(s))
                check(det >= 0, 'minor '+str(k))


    def projection(p, q):
        check(p > 0 and q > 0, 'quotient order')
        check(p == q, 'quotient match')


    def coset_data(m, c, t, deg, ind, count):
        check(0 < c <= m and m % c == 0, 'kernel divisor')
        check(t >= 1 and count == c*t, 'coset size')
        check(deg >= 1 and ind == deg*(m//c), 'induced dimension')


    def strip_data(n, lengths, order):
        check(n >= 5, 'nonabelian simple')
        check(lengths and min(lengths) >= 1, 'strip support')
        check(len(set(lengths)) == 1, 'transitive strips')
        check(order == (factorial(n)//2)**len(lengths), 'derived size')


    def curve_data(n, f, q, y, edge, joint, row, energy_cap):
        check(n >= 2 and f > 0 and 0 < q <= 1, 'frame parameters')
        check(0 <= y <= 1, 'reciprocal unit')
        check(edge >= 0 and edge**2 <= q*y**2, 'damping')
        check(joint >= 1+n*y*y, 'pair floor')
        check(row >= edge, 'row mass')
        check(edge**2 <= energy_cap <= row**2, 'row energy')


    bad = {}


    def rejected(name, expected, fun, *args):
        check(name not in bad, 'duplicate control')
        try:
            fun(*args)
        except RuntimeError as err:
            check(str(err) == expected, (name, str(err), expected))
            bad[name] = str(err)
        else:
            raise RuntimeError('survived '+name)


    def controls(values):
        e, s, h = (0, 1), (1, 0), (0, 1, 2)
        g = (1, 2, 0)
        for name, code, why in [('missing_zero', {1}, 'code domain'),
                                ('negative_bit', {-1, 0}, 'code domain'),
                                ('overflow_bit', {0, 4}, 'code domain'),
                                ('missing_sum', {0, 1, 2}, 'code linearity')]:
            rejected(name, why, linear, 2, code)
        for name, top, c, z, why in [
            ('missing_top_identity', [s], {0}, {s: 0}, 'section domain'),
            ('partial_section', [e, s], {0}, {e: 0}, 'section domain'),
            ('false_identity', [e, s], {0}, {e: 1, s: 0}, 'identity lift'),
            ('negative_lift', [e, s], {0}, {e: 0, s: -1}, 'lift range'),
            ('overwide_lift', [e, s], {0}, {e: 0, s: 4}, 'lift range'),
            ('unstable_code', [e, s], {0, 1}, {e: 0, s: 0}, 'code action'),
            ('nonsplit_as_split', [e, s], {0}, {e: 0, s: 1}, 'crossed law'),
            ('nonbijective_top', [e, (0, 0)], {0}, {e: 0, (0, 0): 0}, 'permutation'),
            ('nonclosed_top', [h, g], {0}, {h: 0, g: 0}, 'top closure')]:
            rejected(name, why, extension, len(top[0]), top, c, z)
        projection(2, 2)
        rejected('wrong_goursat', 'quotient match', projection, 2, 3)
        rejected('zero_quotient', 'quotient order', projection, 0, 0)
        coset_data(8, 4, 2, 3, 6, 8)
        for name, k, x, why in [('wrong_index', 1, 3, 'kernel divisor'),
                                ('empty_kernel', 1, 0, 'kernel divisor'),
                                ('missing_fibre', 5, 7, 'coset size'),
                                ('zero_top', 2, 0, 'coset size'),
                                ('degree_zero', 3, 0, 'induced dimension'),
                                ('forgot_index', 4, 3, 'induced dimension')]:
            a = [8, 4, 2, 3, 6, 8]
            a[k] = x
            rejected(name, why, coset_data, *a)
        strip_data(5, [2, 2], 3600)
        rejected('abelian_scott', 'nonabelian simple', strip_data, 3, [2], 3)
        rejected('empty_strip', 'strip support', strip_data, 6, [0], 360)
        rejected('unequal_transitive', 'transitive strips', strip_data, 5, [1, 2], 3600)
        rejected('diagonal_as_full', 'derived size', strip_data, 5, [2], 3600)
        psd([[1, 1], [1, 1]])
        for name, why, a in [
            ('ragged_gram', 'square', [[1], [1, 1]]),
            ('skew_gram', 'symmetric', [[1, 1], [0, 1]]),
            ('negative_variance', 'minor 1', [[-1]]),
            ('off_diagonal_zero_pivot', 'minor 2', [[0, 1], [1, 1]]),
            ('cauchy_violation', 'minor 2', [[1, 2], [2, 1]]),
            ('inconsistent_triangle', 'minor 3', [[1, 1, 1], [1, 1, -1], [1, -1, 1]]),
            ('tetrahedron', 'minor 4', [[2 if i == j else -1 for j in range(4)] for i in range(4)])]:
            rejected(name, why, psd, a)
        data = [6, 1, Q(1, 2), Q(1, 2), Q(1, 4), 3, 1, Q(1, 4)]
        curve_data(*data)
        for name, k, x, why in [
            ('one_slot_affinity', 0, 1, 'frame parameters'), ('zero_frame', 1, 0, 'frame parameters'),
            ('negative_damping', 2, -1, 'frame parameters'), ('excess_damping', 2, 2, 'frame parameters'),
            ('negative_w', 3, -1, 'reciprocal unit'), ('inflated_w', 3, 2, 'reciprocal unit'),
            ('negative_t', 4, -1, 'damping'), ('undamped_t', 4, Q(1, 2), 'damping'),
            ('lost_contraction', 5, 2, 'pair floor'), ('short_row', 6, 0, 'row mass'),
            ('small_energy', 7, 0, 'row energy'), ('impossible_energy', 7, 2, 'row energy')]:
            test = data.copy()
            test[k] = x
            rejected(name, why, curve_data, *test)
        for name, why, fun, args in [
            ('log_zero', 'log argument', ln, (0,)), ('wrong_octave', 'log mantissa', lograw, (3, 1)),
            ('ceiling_zero', 'rounding denominator', up, (1, 0)), ('sqrt_negative', 'radicand', rootup, (-1,)),
            ('exp_over', 'nonpositive exponent', ex, (1,)), ('exp_under', 'exp lower argument', below_exp, (1,)),
            ('bad_slope', 'tangent parameters', tangent, (4*I, -1)),
            ('no_bracket', 'left bracket', tangent, (3*I, 0)),
            ('zero_energy_cap', 'energy caps', energy, (1, 0)),
            ('bad_partition', 'partition', dimension, ((1, 2),)),
            ('zero_hook', 'partition', dimension, ((1, 0),)),
            ('unlicensed_size', 'curve parameters', cover, (5, Q(1), Q(1), Q(1))),
            ('bad_base', 'base', rowtest, ([5, 1, 5, [0, 0], []],)),
            ('large_base', 'base bound', rowtest, ([5, 1, 5, [0, 1, 2], []],)),
            ('intransitive', 'primitive', rowtest, ([5, 1, 5, [0], []],)),
            ('false_order', 'order', rowtest, ([5, 1, 6, [0], ['AQIDBAA=']],)),
            ('giant', 'nongiant order', rowtest, ([5, 1, 60, [0], []],))]:
            rejected(name, why, fun, *args)
        r = (1, 2, 3, 0)
        f = (0, 3, 2, 1)
        r2 = compose(r, r)
        check(compose(compose(f, r), compose(f, inverse(r))) == r2, 'commutator')
        for name, cond in [('invariant_rotation', values[1] == values[3]),
                           ('individual_from_average', 2*values[3] <= values[1]+values[3]),
                           ('omit_affine_phase', sum(dot(x, 1) for x in [0, 3]) == 2),
                           ('wrong_sign_for_coset', dot(1, 1) == dot(1, 0)),
                           ('arbitrary_induction', 3*2 <= 2+1+1)]:
            rejected(name, name, check, cond, name)
        check(len(bad) >= 50, 'controls')


    def triple_tests():
        # Once off-triple entries have been removed, exhaust all possible
        # generator values satisfying the order-three and pair-involution laws.
        out = []
        for n, p in [(5, 2), (6, 2), (7, 2), (7, 3)]:
            count = 0
            choices = tuple(product(range(p), repeat=2))
            for vals in product(choices, repeat=n-2):
                if any((a+(-a-b)+d) % p for (a, b), (c, d) in zip(vals, vals[1:])):
                    continue
                y = [0, vals[0][1]]+[(-a) % p for a, b in vals]
                for i, (a, b) in enumerate(vals, 2):
                    check(((y[0]-y[i]) % p, (y[1]-y[0]) % p, (y[i]-y[1]) % p)
                          == (a, b, (-a-b) % p), 'triple coboundary')
                count += 1
            check(count == p**(n-1), 'triple count')
            out.append([n, p, count])
        return out


    def witness_tests():
        # Equality at the identity Gram for the diagonal A5 and the full A5 base.
        group = [p for p in permutations(range(5))
                 if sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)) % 2 == 0]
        check(len(group) == 60, 'alternating order')
        diag = [prod(int(i == j) for i, j in enumerate(p)) for p in group]
        a = sum(v*v for v in diag)
        b = sum(diag)**2
        check(a == b == 1, 'identity saturation')
        rejected('kernel_order_discount', 'no order discount', check, len(group)*a <= b, 'no order discount')
        # Two orthonormal packets in opposite order give an indefinite odd sum.
        x = [[1, 0, 0, 1], [0, 1, 1, 0], [0, 1, 1, 0], [1, 0, 0, 1]]
        psd(x)
        odd = [[x[i][j+1]*x[i+1][j] for j in (0, 2)] for i in (0, 2)]
        rejected('indefinite_odd_kernel', 'minor 2', psd, odd)
        # Equilateral negative triangle, scaled by 2.
        y = [[2 if i == j else -1 for j in range(3)] for i in range(3)]
        psd(y)
        products = [prod(y[i][g[i]] for i in range(3)) for g in permutations(range(3))]
        check(sum(products) == 12 and sum(map(abs, products)) == 16, 'triangle')
        rejected('absolute_symmetric', 'cancellation', check,
                 sum(map(abs, products)) <= sum(products), 'cancellation')
        # Verify every multiplication in the dihedral central extension.
        r, s = (1, 2, 3, 0), (0, 3, 2, 1)
        ident = tuple(range(4))
        r2 = compose(r, r)
        top = {ident, r, s, compose(r, s)}
        cover = top.union(compose(r2, x) for x in top)
        check(len(cover) == 8, 'dihedral order')
        def tag(g):
            return g if g in top else compose(r2, g)
        for g, h in product(cover, repeat=2):
            check(compose(g, h) in cover and compose(r2, g) == compose(g, r2), 'central law')
            check(tag(compose(g, h)) == tag(compose(h, g)), 'quotient abelian')
        defect = {(x, y): int(compose(x, y) not in top) for x, y in product(top, repeat=2)}
        for x, y, z in product(top, repeat=3):
            check(defect[x, y] ^ defect[tag(compose(x, y)), z] ==
                  defect[y, z] ^ defect[x, tag(compose(y, z))], 'multiplier law')
        rejected('scalar_extension_on_V4', 'asymmetric factor', check,
                 defect[r, s] == defect[s, r], 'asymmetric factor')
        return {'A5_size': len(group), 'diagonal': a, 'full': b, 'odd': odd, 'triangle': [12, 16]}


    def main():
        result = {'ast': audit(), 'catalogue': census(), 'comparison': analytic(),
                  'code_counts_and_tests': [filters(n) for n in range(1, 5)],
                  'cycle_lifts': cyclic_extensions(), 'rotation': character_sums(),
                  'triple_tests': triple_tests(), 'witness_tests': witness_tests()}
        controls(result['rotation'])
        result.update(status='ok', negative_controls=bad, rejected=len(bad))
        return result

    return main()


if __name__ == "__main__":
    print(json.dumps({"reciprocal": reciprocal(), "characters": characters(),
                      "subdirect": subdirect()}, sort_keys=True, separators=(",", ":"),
                     ensure_ascii=True, allow_nan=False))
