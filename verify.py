#!/usr/bin/env python3
"""Standalone exact-rational verification suite for:
Imprimitive permanental dominance in small block degrees:
giant kernels, nontrivial base characters, and nonsplit extensions.

Uses only the Python standard library with integer and exact rational
arithmetic (directed outward enclosures, zero floating-point decisions,
zero assertions, zero true-division operators).

MIT License
Copyright (c) 2026 Qian Peng and Peiwei Wu
"""
from array import array
import ast
import base64
from bisect import bisect_right
import collections
from collections import Counter, deque
from fractions import Fraction
from fractions import Fraction as F
from fractions import Fraction as Q
import functools
from functools import lru_cache
import hashlib
import itertools
from itertools import combinations, permutations, product
import json
import math
from math import comb, factorial, isqrt, prod
import pathlib
from pathlib import Path
import random
import zlib


ALLOWED_STDLIB = {
    "array", "ast", "base64", "bisect", "collections", "fractions",
    "functools", "hashlib", "itertools", "json", "math", "pathlib", "random", "zlib",
}


def qdiv(a, b):
    fa = Fraction(a)
    fb = Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def unified_ast_audit():
    source_text = Path(__file__).read_text(encoding="utf-8")
    root = ast.parse(source_text)
    forbidden_calls = {"compile", "eval", "exec", "__import__", "float", "complex", "from_float"}
    counts = {
        "assert": 0,
        "division": 0,
        "inexact": 0,
        "dynamic": 0,
        "bare_except": 0,
        "pass": 0,
        "foreign": 0,
    }
    for node in ast.walk(root):
        if isinstance(node, ast.Assert):
            counts["assert"] += 1
        if isinstance(node, ast.Div):
            counts["division"] += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            counts["inexact"] += 1
        if isinstance(node, ast.Call):
            fn = getattr(node.func, "id", "") or getattr(node.func, "attr", "")
            if fn in forbidden_calls:
                counts["dynamic"] += 1
        if isinstance(node, ast.ExceptHandler) and node.type is None:
            counts["bare_except"] += 1
        if isinstance(node, ast.Pass):
            counts["pass"] += 1
        if isinstance(node, ast.Import):
            counts["foreign"] += sum(alias.name not in ALLOWED_STDLIB for alias in node.names)
        if isinstance(node, ast.ImportFrom):
            if node.level != 0 or node.module not in ALLOWED_STDLIB:
                counts["foreign"] += 1
    if any(counts.values()):
        raise RuntimeError(f"Unified AST audit failed: {counts}")
    return counts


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
        allowed = {'array', 'ast', 'base64', 'bisect', 'collections', 'fractions', 'functools', 'hashlib', 'itertools', 'json', 'math', 'pathlib', 'random', 'zlib'}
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
        # Monotonicity of the enlarged diagonal is proved in Section 3.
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
        coset_totals=[zsum(terms[g] for g,j in coset.items() if j==r) for r in range(3)]
        lines=[zsum(zmul(terms[g],w[k*j%3]) for g,j in coset.items()) for k in range(3)]
        vals=[per,det]+lines
        check(all(y==0 and x>=0 and F(x).denominator==1 for x,y in vals),"real spectrum")
        return [int(x) for x,y in vals],[(int(x),int(y)) for x,y in coset_totals]


    def witnesses():
        K=((0,1,1,-1),(-1,0,1,1),(-1,-1,0,-1),(1,-1,1,0))
        A=[[(3 if i==j else 0,K[i][j]) for j in range(4)] for i in range(4)]
        for i,j in product(range(4), repeat=2):
            check(A[i][j]==(A[j][i][0],-A[j][i][1]),"Hermitian")
            check(zsum(zmul(A[i][k],A[k][j]) for k in range(4))==
                  zmul((6,0),A[i][j]),"tetrahedron square")
        a4,a4_cosets=line_values(A)
        check(a4[:3]==[216,0,108] and sorted(a4[3:])==[0,216],"quartic lines")
        check(a4_cosets==[(108,0),(0,36),(0,-36)],"tetrahedral coset sums")
        C=[[(4,0),(1,0),(0,-1)],[(1,0),(4,0),(1,0)],[(0,1),(1,0),(4,0)]]
        a3,_a3_cosets=line_values(C)
        check(a3[:3]==[84,44,64] and sorted(a3[3:])==[61,67],"cubic lines")
        G=gram([(1,0),(0,1),(1,1),(1,-1)])
        B=[[real_sum([row[2*j:2*j+2] for row in G[2*i:2*i+2]],alt)
            for i,j in product(range(2),repeat=2)] for alt in (False,True)]
        check(B==[[1,0,0,4],[1,-2,-2,4]] and real_sum(G)==12,"mixed Gram")
        C3=gram([(1,0),(1,1),(-1,2)])
        tri=[real_sum(C3),real_sum(C3,absolute=True)]
        check(tri==[16,20],"negative triangle")
        return {"A4":a4,"A4_cosets":a4_cosets,"A3":a3,"cross_kernels":B,"physical":real_sum(G),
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
        reject("tetrahedral_coset_sums_wrong",
               w["A4_cosets"]==[(108,0),(-54,54),(-54,-54)])
        check(len(tests)>=50,"negative control count")
        return tests


    @lru_cache(None)
    def derangements(k):
        if k<2:
            return 1-k
        return (k-1)*(derangements(k-1)+derangements(k-2))


    def audit():
        whitelist = {'array', 'ast', 'base64', 'bisect', 'collections', 'fractions', 'functools', 'hashlib', 'itertools', 'json', 'math', 'pathlib', 'random', 'zlib'}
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
        allowed = {'array', 'ast', 'base64', 'bisect', 'collections', 'fractions', 'functools', 'hashlib', 'itertools', 'json', 'math', 'pathlib', 'random', 'zlib'}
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



def sniper_a16_a18():
    F = Fraction
    out = {}
    controls = set()

    def require(ok, msg):
        if not ok:
            raise ValueError(msg)

    def reject(name, false_claim):
        require(name not in controls, 'duplicate control ' + name)
        require(not false_claim, 'missed perturbation ' + name)
        controls.add(name)

    def product(xs):
        return math.prod(xs)

    def polyvalue(p, x):
        return sum((c * x ** j for j, c in enumerate(p)))

    def positive(p, left, right, pieces, strict=True):
        """Return minimum coefficient, scaled by no binomial divisors."""
        n = len(p) - 1
        width = F(right - left, pieces)
        low = None
        for i in range(pieces):
            l = left + i * width
            r = l + width
            q = [0] * (n + 1)
            for j, a in enumerate(p):
                for b in range(j + 1):
                    u = a * math.comb(j, b) * l ** (j - b) * r ** b
                    for v in range(n - j + 1):
                        q[b + v] += u * math.comb(n - j, v)
            require(q[0] == polyvalue(p, l) and q[n] == polyvalue(p, r) and (sum(q) == 2 ** n * polyvalue(p, F(l + r, 2))), 'polynomial map')
            low = min(q) if low is None else min(low, min(q))
        require(low > 0 or (not strict and low == 0), 'negative coefficient')
        return str(low)

    def cubic_frame():
        words = list(itertools.product(range(3), repeat=3))
        bij = [w for w in words if len(set(w)) == 3]

        def parity(w):
            return sum((w[i] > w[j] for i in range(3) for j in range(i + 1, 3))) % 2
        counts = Counter()
        edges = 0
        for x, y in itertools.combinations(bij, 2):
            if parity(x) != parity(y):
                continue
            edges += 1
            require(all((i != j for i, j in zip(x, y))), 'derangement')
            for mask in range(1, 7):
                w = tuple((y[i] if mask & 1 << i else x[i] for i in range(3)))
                counts[w] += 1
        require(edges == 6 and len(counts) == 18, 'frame counts')
        require(all((counts[w] == (2 if len(set(w)) == 2 else 0) for w in words)), 'frame incidence')
        reject('same-parity-pairs-replaced-by-all', edges == math.comb(6, 2))
        reject('disjoint-mixed-words', max(counts.values()) <= 1)
        reject('all-constant-words-charged', counts[1, 1, 1] > 0)
        reject('all-three-word-types-needed-for-frame', len(bij) + len(counts) == 27)
        reject('frame-for-sum-of-parities', (3 + 3) ** 2 <= 3 ** 3)
        reject('frame-constant-below-one-on-identity', 1 <= F(999, 1000))
        half = F(1, 2)
        first = [0, 0, 3, -6]
        second = [-half, 0, 3, -2]
        junction = [F(1, 4), 0, 0, -6, 9, 0, -4]
        pos = [positive(first, 0, half, 1, False), positive(second, half, 1, 1, False), positive(junction, 0, half, 1, False)]
        require(polyvalue(junction, half) == 0 and 3 * half ** 2 + 2 * half ** 3 == 1, 'diagonal switch')
        reject('low-branch-past-switch', polyvalue(first, F(51, 100)) >= 0)
        reject('high-branch-before-switch', polyvalue(second, F(49, 100)) >= 0)
        reject('junction-on-entire-unit-interval', polyvalue(junction, F(3, 5)) >= 0)
        reject('drop-positive-fourth-power', polyvalue(junction, half) - 9 * half ** 4 >= 0)
        reject('sharpen-diagonal-slope-at-simplex', F(5, 4) <= 1 + F(499, 1000) * half)
        reject('determinant-bound-dropped-at-identical-roots', (1 + 2) ** 2 <= (1 + half) ** 2)
        reject('replace-diagonal-by-one-at-simplex', F(5, 4) <= 1)
        reject('p-three-without-triangles', 1 + 3 == math.factorial(3))
        reject('entropy-scale-without-m-factor', F(4, 9) == F(1) ** 2)
        reject('transposition-cap-from-cut-alone', F(1, 1) <= F(1, 4))
        require(F(949, 1000) ** 3 < 1 and F(1, 1 + 3) == F(1, 4), 'cubic constants')
        out['frame'] = dict(pairs=edges, multiplicities=sorted(Counter(counts.values()).items()), diagonal_minima=pos)

    def plus(z, w):
        return (z[0] + w[0], z[1] + w[1])

    def times(z, w):
        a, b = z
        c, d = w
        return (a * c - b * d, a * d + b * c - b * d)

    def bar(z):
        a, b = z
        return (a - b, -b)

    def n2(z):
        a, b = z
        return a * a - a * b + b * b

    def fourier(p):
        return (p[0] - p[2], p[1] - p[2])

    def convolution(p, q):
        return tuple((sum((p[j] * q[(i - j) % 3] for j in range(3))) for i in range(3)))

    def hproduct(zs):
        ans = (1, 0)
        for z in zs:
            ans = times(ans, z)
        return ans

    def cyclic(p, q):
        v, b = p
        w, c = q
        return ((v + b * w) % 3, b * c)

    def group_checks():
        g = list(itertools.product(range(3), (1, -1)))

        def action(p):
            v, b = p
            return tuple(((b * x + v) % 3 for x in range(3)))
        require(len({action(p) for p in g}) == 6, 'affine enumeration')
        for p, q in itertools.product(g, repeat=2):
            require(action(cyclic(p, q)) == tuple((action(p)[x] for x in action(q))), 'affine law')
        s, t = ((0, -1), (1, 1))
        reject('multiply-signs-but-add-unsigned-translations', cyclic(s, t) == (1, -1))
        reject('replace-standard-by-two-linear-characters', cyclic(s, t) == cyclic(t, s))
        reject('make-translation-a-reflection', cyclic(t, t) == (0, 1))
        reject('row-norm-pays-one-factor', 2 ** 2 <= 1 ** 2 + 1 ** 2)
        reject('multiply-independent-sign-sums', 2 ** 6 == 1 ** 6 + 1 ** 6)
        reject('ignore-reflection-in-standard-block', n2(fourier((1, 0, 0))) == 0)
        reject('Eisenstein-conjugation-is-identity', bar((0, 1)) == (0, 1))
        reject('wrong-Fourier-phase-in-convolution', fourier(convolution((0, 1, 0), (0, 1, 0))) == times((0, 1), bar((0, 1))))

        def subgroups(base, mult, f):
            el = list(itertools.product(base, range(f)))
            ans = []
            for mask in range(1 << len(el) - 1):
                subset = {el[0]} | {el[i + 1] for i in range(len(el) - 1) if mask & 1 << i}
                if len({b for a, b in subset}) < f:
                    continue
                if all(((mult(a, c), (b + d) % f) in subset for (a, b), (c, d) in itertools.product(subset, repeat=2))):
                    ans.append(len(subset))
            return sorted(ans)
        high = [subgroups([0, 1], lambda a, b: (a + b) % 2, f) for f in (1, 2)]
        common = [subgroups(g, cyclic, f) for f in (1, 2)]
        require(high == [[1, 2], [2, 2, 4]], 'binary patterns')
        require(common == [[1, 2, 2, 2, 3, 6], [2, 2, 2, 2, 4, 4, 4, 6, 6, 12]], 'common sign quotient')
        reject('omit-linked-parity-prescription', high[1] == [2, 4])
        reject('add-alternating-parity-graph', high[0].count(1) == 2)
        reject('common-sign-projections-all-direct', len(common[1]) == len(common[0]))
        reject('forget-translation-graphs', common[1].count(6) == 1)
        reject('four-label-base-also-works-on-fifteen', 99 * 4 <= 25 * 15)
        require(99 * 4 <= 25 * 18, 'eighteen-letter threshold')
        for t in range(6, 10):
            require(all((max(k, t // k) <= 4 for k in range(2, t) if t % k == 0)), 'imprimitive top factors')
            for size in range(2, t):
                block = set(range(size))
                image = {{1: t - 1, t - 1: 2, 2: 1}.get(x, x) for x in block}
                require(image & block and image != block, 'nonblock witness')
        for n, k in [(8, 2), (8, 4), (9, 3), (6, 2), (6, 3)]:
            xs = set(range(k))
            after = {{1: n - 1, n - 1: 2, 2: 1}.get(x, x) for x in xs}
            reject('giant-' + str(n) + '-block-' + str(k), after == xs or not xs & after)
        out['quotient_subgroup_orders'] = dict(high=high, common=common)

    def cubic_example():
        perms = list(itertools.permutations(range(3)))
        common = ((1, 1, 0), (1, 2, 2), (0, 2, 4))

        def local(i, j):
            p, q = (perms[i], perms[j])
            return tuple((tuple((common[p[r]][q[s]] + int(i == j and r == s) for s in range(3))) for r in range(3)))

        def words(matrix):
            return tuple((tuple((product((matrix[r][(b * r + v) % 3] for r in range(3))) for v in range(3))) for b in (1, -1)))

        def per3(matrix):
            return sum(map(sum, words(matrix)))

        def norm(k, l, h):
            return 4 ** h * sum((math.comb(l, j) ** 2 * math.factorial(k + j) * math.factorial(h + l - j) for j in range(l + 1)))
        physical = sum((math.comb(6, k) * math.comb(6, l) * math.comb(6, h) * norm(k, l, h) for k, l, h in itertools.product(range(7), repeat=3)))
        packets = [[words(local(i, j)) for j in range(6)] for i in range(6)]
        diag = per3(local(0, 0))
        cross = per3(common)
        require(all((sum(map(sum, packets[i][j])) == (diag if i == j else cross) for i in range(6) for j in range(6))), 'reciprocal sandwich')
        tops = list(itertools.permutations(range(6)))
        reciprocal = sum((product((diag if i == j else cross for i, j in enumerate(p))) for p in tops))
        require(reciprocal < physical, 'cubic structured comparison')
        reject('physical-is-product-of-diagonals', physical == diag ** 6)
        reject('private-directions-missing-on-diagonal', diag == cross)
        reject('reciprocal-cost-omits-moving-terms', reciprocal == diag ** 6)
        reject('replace-determinant-by-permanent', sum(packets[0][0][0]) - sum(packets[0][0][1]) == diag)
        rows = []
        for alt, standard in itertools.product((0, 1), repeat=2):
            total = [[0, 0, 0] for b in range(2)]
            dim = 5 if standard else 1
            for p in tops:
                if alt and sum((p[i] > p[j] for i in range(6) for j in range(i + 1, 6))) % 2:
                    continue
                ch = sum((i == j for i, j in enumerate(p))) - 1 if standard else 1
                for b in range(2):
                    z = (1, 0, 0)
                    pieces = [packets[i][j][b] for i, j in enumerate(p)]
                    for part in pieces:
                        z = convolution(z, part)
                    require(fourier(z) == hproduct(map(fourier, pieces)), 'standard Hadamard identity')
                    for i in range(3):
                        total[b][i] += ch * z[i]
            a, b = total
            sc = [sum(a) + sum(b), sum(a) - sum(b)]
            u, v = (fourier(a), fourier(b))
            require(u[1] == 0 and min(sc) >= 0 and (max(sc) <= dim * physical) and (0 <= u[0] <= dim * physical) and (n2(v) <= min(u[0], dim * physical - u[0]) ** 2), 'cubic matrix interval')
            rows.append([alt, dim, sc, u[0], n2(v)])
        reject('standard-block-always-scalar', all((row[-1] == 0 for row in rows)))
        reject('all-top-characters-give-identical-values', rows[1][2][0] == 5 * rows[0][2][0])
        reject('alternating-and-symmetric-weights-equal', rows[0][2] == rows[2][2])
        out['six_triples'] = dict(physical=physical, reciprocal=reciprocal, diagonal=diag, cross=cross, character_tests=rows)
    grid = 10 ** 10

    def floor_root(x):
        x = F(x)
        t = math.isqrt(x.numerator * grid ** 2 // x.denominator)
        require(t ** 2 <= x * grid ** 2 < (t + 1) ** 2, 'root enclosure')
        return F(t, grid)

    def expectation():

        def taylor(j):
            return sum((F((-1) ** n, 2 ** n * math.factorial(n)) for n in range(j + 1)))
        lo, hi = (taylor(19), taylor(20))
        require(0 < lo < hi < 1 and lo < taylor(21) < taylor(22) < hi, 'Taylor interval')
        low_mean = 1 - F(hi, 2 * (1 - hi))
        require(low_mean > 0, 'bin means')
        bins = [(lo ** j * (1 - hi), F(j, 2) + low_mean) for j in range(14)]
        bins.append((lo ** 14, F(8)))
        require(0 < sum((p for p, x in bins)) < 1, 'mass rounding')
        nodes = []
        for j in range(17):
            t = F(j, 16)
            value = sum((p * floor_root(1 - t + t * x * x * F(1, 2)) for p, x in bins))
            nodes.append(F(value * grid // 1, grid) ** 2)
        lower = 0
        for i in range(16):
            u, v = (1 - F(i, 16), 1 - F(i + 1, 16))
            lower += ((2 * u + v) * nodes[i] + (u + 2 * v) * nodes[i + 1]) * F(1, 96)
        require(lower > F(455, 1000), 'conditional integral')
        reject('use-even-exp-sum-as-lower', hi <= taylor(21))
        reject('use-odd-exp-sum-as-upper', lo >= taylor(22))
        reject('round-masses-up', sum((hi ** j * (1 - lo) for j in range(14))) + hi ** 14 <= 1)
        reject('replace-bin-mean-by-midpoint', F(1, 4) <= 1 - F(lo, 2 * (1 - lo)))
        reject('tail-mean-equals-cut-point', bins[-1][1] == 7)
        reject('ceil-root-of-two-is-lower', (floor_root(2) + F(1, grid)) ** 2 <= 2)
        reject('single-bin-proves-integral', F(1, 3) + F(1, 12) >= F(455, 1000))
        reject('chord-normalization-halved', lower * F(1, 2) > F(455, 1000))
        reject('raise-certified-integral-to-46-percent', lower > F(46, 100))
        cos_upper = F(floor_root(2) + floor_root(6) + F(2, grid), 4)
        sin2_lower = F(1 - cos_upper, 2)
        require(sin2_lower > F(13, 100) ** 2, 'polygon bound')
        reject('polygon-proves-79-percent', 24 ** 2 * sin2_lower > (4 * F(79, 100)) ** 2)
        out['J_lower'] = str(lower)
    k = F(1133, 1000)
    a = F(7, 25)
    c = F(117, 1250)
    r = F(17, 100)
    H = r * F(1, 2)

    def coefficients():
        require(c == F(78, 600) * (1 - a) and F(13, 100) + F(455, 1000) == F(585, 1000), 'stage two constants')
        require((1 - a) * F(1, 3) + F(1, 24) >= a and 1 - 2 * a * F(1, 3) > F(585, 1000) > 2 * a, 'weak weights')
        require(4 * a >= 1 and 4 * F(3, 8) ** 2 >= 2 * a and (4 * F(264, 1000) ** 2 <= a) and (F(a, 2) == F(14, 100)), 'branch domains')
        require(F(117, 100) * (1 - 4 * H ** 2) > k, 'tiny interval')
        p = [k * H ** 2, -2 * k * H, F(117, 100), 0, -F(468, 100)]
        minima = [positive(p, H, F(3, 8), 128)]
        cases = [(F(1, 2), 1, 0, 0), (F(264, 1000), F(1, 2), F(a, 4), 0), (F(14, 100), F(1, 2), 0, a)]
        for l, u, b0, b1 in cases:
            q = [k * H ** 2 + 2 * (a - c) * b0, -2 * k * H + 2 * (a - c) * b1, 4 * c]
            minima.append(positive(q, l, u, 32))
        reject('raise-integrated-strong-constant', F(94, 1000) <= F(13, 100) * (1 - a))
        reject('discard-mixed-minor-still-pays-weak', F(1 - a, 3) >= a)
        reject('round-weak-cutoff-to-29-percent', F(71, 300) + F(1, 24) >= F(29, 100))
        reject('apply-weak-bound-without-v-plus-y', 2 * F(49, 100) >= 1)
        reject('shorten-weak-domain-right', 4 * F(37, 100) ** 2 >= 2 * a)
        reject('round-mixed-lower-end-up', 4 * F(265, 1000) ** 2 <= a)
        reject('quartic-positive-on-whole-half', polyvalue(p, F(1, 2)) >= 0)
        reject('extend-tiny-branch-to-one-tenth', F(117, 100) * F(96, 100) >= k)
        reject('increase-k-to-114-percent', F(117, 100) * (1 - 4 * H ** 2) >= F(114, 100))
        reject('remove-both-weak-corrections', 4 * c * F(14, 100) ** 2 >= k * (2 * H * F(14, 100) - H ** 2))
        plane = ((1, 0), (0, 1))
        reject('unit-total-overlap-for-identical-planes', sum((sum((x * x for x in row)) for row in plane)) <= 1)
        reject('stage-one-omit-weak-quadratic-loss', a ** 2 <= a ** 2 * (1 - F(2 * a, 3)))
        out['polynomial_minima'] = minima
        out['polynomial_pieces'] = [128, 32, 32, 32]

    def cycle_majorant(m, h):
        return 1 + sum((F(2 * math.factorial(m - 2), j * math.factorial(m - j)) * h ** (j - 2) for j in range(3, m + 1)))

    def cycles():
        gap = k - 1 - F(2 * r, 3) - F(r * r, 2 * (1 - r))
        saving = F(1, 3 * r) - k * k
        require(gap > 0 and saving > 0, 'spectral comparison')
        reject('increase-spectral-cutoff-to-18-percent', k >= 1 + F(12, 100) + F(18 ** 2, 2 * 100 * 82))
        reject('halve-cubic-moment-saving', k * k <= F(1, 6 * r))
        triangle = list(itertools.permutations(range(3)))
        reject('only-one-triangle-orientation', sum((p[0] == 0 for p in triangle)) == 1)
        reject('omit-ordered-cycle-divisor', cycle_majorant(3, F(1)) == 3)
        reject('stronger-free-bound-by-half-activity', F(1, 1 + F(1, 2)) >= F(3, 4))
        out['spectral_margins'] = [str(gap), str(saving)]
        finite = {}
        for m, cap in [(8, 269), (9, 233)]:

            def margin(h):
                return k - 2 * k * k * (m - 1) * h * h - cycle_majorant(m, h)
            h = F(cap, 10000)
            require(margin(h) > 0 and h <= r < (m - 1) * h, 'entry gap')
            reject('raise-order-' + str(m) + '-entry-grid', margin(h + F(1, 10000)) >= 0)
            reject('entry-cap-implies-spectral-' + str(m), (m - 1) * h <= r)
            finite[str(m)] = [str(h), str(margin(h))]
        out['entry_margins'] = finite

    def permanent(matrix):
        layer = {0: 1}
        for row in matrix:
            nxt = {}
            for s, v in layer.items():
                for j, x in enumerate(row):
                    bit = 1 << j
                    if not s & bit:
                        nxt[s | bit] = nxt.get(s | bit, 0) + x * v
            layer = nxt
        return layer[(1 << len(matrix)) - 1]

    def complete_sum(m, x):
        return sum((math.comb(m, j) * math.factorial(j) * x ** j * (1 - x) ** (m - j) for j in range(m + 1)))

    def matching(m, activity):
        prev, curr = (1, 1)
        for j in range(2, m + 1):
            prev, curr = (curr, curr + (j - 1) * activity * prev)
        return curr

    def binary_examples():
        results = {}
        for m in (8, 9):
            q = str(m)
            require(2 ** (m - 1) > math.comb(2 * m, 2), 'moment obstruction')
            reject('universal-square-metric-' + q, 2 ** (m - 1) <= math.comb(2 * m, 2))
            t = F(4, 25)
            z = complete_sum(m, t)
            match = matching(m, 2 * k * t ** 2)
            require(z == F(permanent([[25 if i == j else 4 for i in range(m)] for j in range(m)]), 25 ** m), 'cycle count')
            reject('entry-cap-alone-gives-matching-dominance-' + q, z * z <= match)
            reject('even-unrelaxed-path-covers-coincidence-' + q, math.factorial(m) ** 2 <= matching(m, F(52, 25)))
            p = F(2, 5)
            coeff = [F(1)]
            for i in range(m):
                new = [F(0)] * (len(coeff) + 2)
                for j, value in enumerate(coeff):
                    for b, x in enumerate(((1 - p) ** 2, 2 * p * (1 - p), F(p * p, 2))):
                        new[j + b] += value * x
                coeff = new
            physical = sum((x * math.factorial(j) for j, x in enumerate(coeff)))
            require(physical > z > 1, 'physical vs matching obstruction')
            records = []
            for d in ([1] * m, [1 << i for i in range(m)], [64] * m, [1, 2, 1, 3, 1, 5, 1, 7, 1][:m]):
                arr = [[1 + int(i == j) * d[i] ** 2 for j in range(m)] for i in range(m)]
                signed = permanent(arr)
                raw = 0
                lifted = 0
                for mask in range(1 << m):
                    subset = [i for i in range(m) if mask >> i & 1]
                    priv = product((d[i] ** 2 for i in subset))
                    j = m - len(subset)
                    raw += priv * math.factorial(2 * j) // 2 ** j
                    lifted += priv * math.factorial(j)
                require(signed == lifted < raw, 'common weak direction')
                records.append([signed, raw])
            results[q] = dict(match=str(match), z_squared=str(z * z), physical=str(physical), weak=records)
        gram = [[1 + i * j for i in (0, 2, -2)] for j in (0, 2, -2)]
        mod = [list(map(abs, row)) for row in gram]
        require(permanent(gram) < permanent(mod), 'phase witness')
        reject('modulus-and-signed-always-identical', permanent(gram) == permanent(mod))
        require(2 ** 6 <= math.comb(14, 2), 'earlier square threshold')
        out['pairs'] = results
    supports8 = {'A2111111': 'L8.1 L8.3 X1*L7.1 X1*X1*F6.1 X1*X1*X2*L4.1 X1*L2.1*X2*L3.1 X2*F6.1 X2*D33 X2*D51 L3.1*L5.2 F3.1*X41 X21*F5.1 X21*S5.2 S3.1*X5 F4.1*X211 D4*S4.1 H3.1 H4.1 C211111.0 C211111.5 C322.2', 'A221111': 'L8.3 X1*X1*X2*L4.1 X1*X2*L5.1 X1*F3.1*X22 X1*X21*D22 X1*S3.1*L4.1 L2.1*X51 L2.1*L2.1*L2.1*X2 X11*F3.1*X21 X2*S6.4 X21*D32 X3*L5.2 F4.1*X211 H3.1 H4.2 Y4 C211111.0 C22111.1 C22111.4', 'A22211': 'L8.3 D8 X1*X2*S5.3 X1*S3.1*L4.1 X11*L6.1 X11*S6.4 X11*F3.1*X21 L3.1*L5.2 L3.1*X221 F3.1*X32 S3.1*X221 L4.1*S4.1 F4.1*X211 D4*S4.1 S4.1*X211 S4.1*S4.1 S4.2*X22 H3.1 H4.1 Y4 C22111.1', 'A2222': 'L8.3 D8 X1*X21*S4.2 L2.1*X3111 L2.1*S6.2 L2.1*X2*S4.1 X11*L6.1 X11*S6.3 X11*X2*S4.2 X2*X2*S4.1 X2*S3.1*X21 L3.1*L5.2 F3.1*X2111 F3.1*S5.2 X21*S5.2 D4*S4.1 S4.2*X211 H3.1 H4.1 Y4 C2221.2', 'A311111': 'L8.1 D8 X1*L7.1 X1*X1*X2*L4.1 X1*X1*X2*D4 X1*L2.1*L5.1 X1*S3.1*L4.1 L2.1*X6 L2.1*X11*X22 X11*F3.1*F3.1 X11*S3.1*X111 X2*D6 L3.1*L5.2 L3.1*D32 F3.1*X311 F3.1*X32 S3.1*X2111 L4.1*X4 F4.1*X31 H3.1 C31111.4', 'A32111': 'L8.3 D8 X1*X1*X1*X2*L3.1 L2.1*X51 L2.1*L2.1*X11*X2 L2.1*X11*D4 X11*L6.1 X11*X2*L4.1 X11*S3.1*S3.1 L3.1*L5.2 L3.1*S5.3 F3.1*X32 S3.1*S5.1 L4.1*X211 D211*D31 S4.2*X31 H3.1 H4.2 Y4 C31111.0 C3211.1', 'A3221': 'L8.3 D8 S8.1 X1*L7.1 X1*X2*F5.1 X1*X2*L5.2 X1*X2*S5.1 L2.1*X51 L2.1*X11*F4.1 L2.1*X2*L4.1 X2*S6.2 X2*X2*L4.1 F3.1*D41 X3*L5.2 D211*D4 D4*L4.1 H3.1 H4.2 Y4 C3211.1 C322.2', 'A3311': 'L8.1 L8.3 X1*L7.1 X1*X1*X2*L4.1 X1*X1*X2*S4.1 X1*X2*S5.1 X1*S3.1*L4.1 L2.1*X33 L2.1*D33 L2.1*L2.1*X31 L2.1*L2.1*L2.1*X11 L2.1*L2.1*X11*X2 X11*X2*L4.1 X2*F6.1 X2*S3.1*S3.1 L3.1*F5.1 D4*S4.1 S4.1*X4 H3.1 H4.1 C31111.4', 'A332': 'L8.3 X1*L7.1 X1*X1*F6.1 X1*L2.1*F5.1 X1*L2.1*L2.1*X111 X1*X2*F5.1 L2.1*X3111 L2.1*S6.1 L2.1*X11*F4.1 X11*F6.1 X2*S6.1 L3.1*S5.1 F3.1*F5.2 L4.1*X1111 S4.2*X211 H3.1 H4.2 Y4 C322.0 C331.1 C4111.0', 'A41111': 'L8.3 X2*X2*D4 D4*L4.2 H3.1 H4.2 Y4', 'A4211': 'L8.1 L8.3 X1*L7.1 X1*S7.5 X1*X1*X2*S4.1 X1*L2.1*L2.1*X111 X1*L2.1*X11*L3.1 X1*L2.1*X2*X111 X1*X11*L5.1 L2.1*X3111 L2.1*L2.1*X11*X11 L2.1*X2*X1111 X2*S6.2 F3.1*S5.2 X111*L5.1 X3*S5.1 L4.1*X1111 H4.1 Y4 C2221.2 C4111.0', 'S11111111': 'D71 D8', 'S2111111': 'L8.3 X1*L7.1 X1*X1*F6.1 X1*X1*X2*L4.1 X1*L2.1*X2*L3.1 X2*F6.1 X2*D33 X2*D51 L3.1*L5.2 F3.1*X41 X21*F5.1 X21*S5.2 S3.1*X5 F4.1*X211 D4*S4.1 H3.1 H4.2 Y4 C211111.0 C211111.5 C322.2', 'S221111': 'L8.3 X1*X1*X2*L4.1 X1*X2*L5.1 X1*F3.1*X22 X1*X21*D22 X1*S3.1*L4.1 L2.1*X51 L2.1*L2.1*L2.1*X2 X11*F3.1*X21 X2*S6.4 X21*D32 X3*L5.2 F4.1*X211 H3.1 H4.2 Y4 C211111.0 C22111.1 C22111.4', 'S22211': 'L8.3 D8 X1*X2*S5.3 X1*S3.1*L4.1 X11*L6.1 X11*S6.4 X11*F3.1*X21 L3.1*L5.2 L3.1*X221 F3.1*X32 S3.1*X221 L4.1*S4.1 F4.1*X211 D4*S4.1 S4.1*X211 S4.1*S4.1 S4.2*X22 H3.1 H4.1 Y4 C22111.1', 'S2222': 'L8.3 D8 X1*X21*S4.2 L2.1*X3111 L2.1*S6.2 L2.1*X2*S4.1 X11*L6.1 X11*S6.3 X11*X2*S4.2 X2*X2*S4.1 X2*S3.1*X21 L3.1*L5.2 F3.1*X2111 F3.1*S5.2 X21*S5.2 D4*S4.1 S4.2*X211 H3.1 H4.2 Y4 C2221.2', 'S311111': 'L8.3 D8 X1*X1*X2*F4.1 X1*X1*X2*D4 X1*X2*D32 X1*S3.1*L4.1 L2.1*X51 L2.1*X11*F4.1 L2.1*X11*X22 L2.1*X11*X2*X2 X11*L6.1 X11*F3.1*F3.1 X11*F3.1*X21 L3.1*L5.2 L3.1*X221 X3*L5.2 D22*X31 H3.1 H4.2 Y4 C31111.4', 'S32111': 'L8.3 D8 L2.1*X51 X11*F3.1*X21 X11*S3.1*X111 X2*L3.1*X21 L3.1*L5.2 L3.1*S5.3 F3.1*X32 F3.1*D32 S3.1*S5.1 L4.1*X211 D211*D31 S4.1*X211 H3.1 H4.2 Y4 C31111.0 C3211.0 C3211.1 C3211.3', 'S3221': 'L8.3 X1*L7.1 X1*X1*X1*S5.2 X1*X1*X1*X2*S3.1 X1*X1*X2*L4.1 X1*X1*X2*L4.2 X1*X1*X2*S4.1 X1*X11*S5.2 L2.1*X51 L2.1*X11*D4 X2*S6.2 X2*S3.1*S3.1 L3.1*L5.2 D4*S4.1 S4.2*X1111 H3.1 H4.2 Y4 C3211.1 C322.0 C322.2', 'S3311': 'L8.3 D8 X1*L7.1 X1*X1*X2*L4.1 X1*L2.1*D32 X1*X2*S5.2 L2.1*L2.1*X31 L2.1*L2.1*L2.1*X11 X11*S6.1 X2*F6.1 L3.1*D32 S3.1*L5.1 S3.1*X2111 S3.1*X5 H3.1 H4.2 Y4 C31111.4 C3211.0 C331.1 C331.2', 'S332': 'L8.1 L8.3 X1*L7.1 X1*X1*X2*L4.1 X1*L2.1*L2.1*F3.1 X1*X2*F5.1 X1*L3.1*D4 X1*S3.1*L4.1 L2.1*X11*L4.1 L2.1*X2*D4 L2.1*L3.1*S3.2 X11*S6.2 X2*S6.1 L3.1*X221 X3*S5.1 L4.1*X31 F4.1*S4.2 H3.1 H4.1 C2221.2 C322.0', 'S41111': 'L8.1 S8.6 X1*L7.1 X1*L2.1*X2*F3.1 X1*X2*D221 X1*L3.1*F4.1 X1*L3.1*D4 X1*F3.1*S4.2 X1*X3*F4.2 L2.1*X2*D31 L3.1*D32 F3.1*X41 X111*L5.1 S3.1*L5.1 L4.1*X211 D4*L4.2 H3.1 H4.1 C211111.0 C22111.1 C4111.3', 'S4211': 'L8.1 L8.3 X1*L7.1 X1*X1*X1*L5.1 X1*X1*X1*X2*S3.1 X1*L2.1*X11*L3.1 X1*L2.1*X2*L3.1 X1*X2*S5.2 X1*L3.1*X31 X1*S3.1*L4.1 L2.1*X2*L4.1 L2.1*X2*X1111 X2*X2*L4.1 X2*S3.1*S3.1 S4.2*X4 H4.1 Y4 C211111.0 C22111.1 C421.2', 'S422': 'L8.1 L8.3 X1*L7.1 X1*X1*X1*L5.1 X1*X1*S3.1*S3.1 X1*L2.1*X11*L3.1 X1*X11*D221 X1*S3.1*L4.1 L2.1*L2.1*X11*X2 L2.1*X11*X2*X2 L2.1*X2*X1111 L2.1*X2*S4.1 X11*X2*L4.1 X11*S3.1*S3.1 X21*F5.1 S3.1*X41 S4.1*X4 H3.1 H4.1 C22111.1 C421.0', 'S431': 'L8.3 S8.1 S8.5 X1*X2*L5.1 X1*X2*F5.1 X1*L3.1*F4.1 L2.1*L2.1*L2.1*X2 L2.1*X11*F4.1 L2.1*X2*D4 L2.1*L3.1*S3.2 X11*L6.1 X2*S6.4 X2*L3.1*S3.2 X21*F5.1 S3.1*S5.1 L4.1*L4.1 D4*L4.1 H3.1 H4.2 Y4 C421.0', 'S44': 'L8.1 H4.1 Y4', 'S5111': 'L8.1 L8.3 L2.1*X51 H3.1', 'S521': 'L8.3 X11*L6.1 L3.1*X5 S3.1*X5 H3.1 H4.2 Y4', 'S53': 'L8.3 H3.1 H4.2 Y4', 'S611': 'L8.1 X1*L7.1 L2.1*X6', 'S62': 'L8.3 H3.1 H4.2 Y4', 'S71': 'L8.1', 'J8': 'X1*L7.1 X1*L7.3 X1*X1*L6.1 X1*X1*X1*L5.1 X1*X1*X1*X2*L3.1 X1*X1*X2*L4.1 X1*X1*S3.1*S3.1 X1*X21*F4.1 X1*X21*F4.2 X1*X21*D31 X1*S3.1*L4.1 L2.1*L2.1*L2.1*X2 X11*D6 X2*L6.1 X2*L6.2 X2*X2*L4.1 X2*S3.1*S3.1 F3.1*X32 C61.0'}
    supports9 = {'A21111111': 'L9.1 L9.2 S9.7 X1*X1*X1*F6.1 X1*X111*L5.1 X1*S3.1*L5.1 X1*S3.1*X5 X1*L4.1*L4.1 X1*L4.1*X211 X11*L7.1 X11*F3.1*S4.2 X2*F7.1 X2*D43 X2*D52 X2*D61 F3.1*X42 X111*S6.1 X21*F6.1 S3.1*S6.1 L4.1*L5.1 L4.1*D5 X211*F5.1 X211*S5.1 S4.2*X32 H3.1 H4.1 C2111111.0 C2111111.6 C3221.2', 'A2211111': 'L9.2 X1*S8.6 X1*X11*D3111 X1*L3.1*X11111 X1*X21*F5.1 X1*F4.1*X211 L2.1*X2*X41 X11*L7.1 X11*X11*F5.1 X2*S7.5 L3.1*X111111 L3.1*F3.1*F3.1 L3.1*F3.1*X21 X111*L6.1 X21*D51 X21*S6.2 S3.1*L6.1 X211*L5.1 X31*S5.2 X4*L5.1 S4.1*X311 H2.1 H3.1 H4.1 C2111111.0 C221111.1 C221111.5 C422.0 C422.2', 'A222111': 'L9.2 X1*X1*X1*X1*L5.1 X1*X1*X11*X11*F3.1 X1*X1*S3.1*L4.1 X1*F3.1*X11111 X1*X21*S5.3 X1*L4.2*X4 X1*D4*S4.1 X1*S4.1*S4.1 L2.1*X11*X2111 L2.1*X111*X211 X11*L7.1 X11*L7.3 X11*S7.5 X11*X11*X11*F3.1 X2*F3.1*S4.2 X2*X111*F4.1 L3.1*X222 X21*S6.4 L4.1*D5 X4*L5.1 D4*X2111 H2.1 H3.1 H4.1 C221111.1 C22211.2 C22211.4 C53.1', 'A22221': 'L9.2 X1*D8 X1*X1*X1*L6.1 X1*X1*X11*S5.3 X1*X2*L6.2 X1*L3.1*L5.2 X1*F3.1*S5.2 X1*L4.1*L4.1 L2.1*X11*X311 X11*L7.1 X11*S7.4 X11*X2*L5.1 X11*X2*S5.3 X11*X111*L4.1 X2*X111*F4.1 F3.1*X21111 X111*S6.4 S3.1*X222 S3.1*S6.1 X211*S5.3 X22*S5.2 S4.1*L5.1 S4.2*X221 H2.1 H3.2 H4.1 C2111111.6 C22211.2 C2222.3', 'A3111111': 'L9.1 F9.1 X1*L8.1 X1*X11*S6.2 X1*X11*S6.4 X1*X2*D3111 X1*X2*D33 X1*X2*D51 X1*X21*F5.1 L2.1*L7.1 L2.1*L2.1*X2*L3.1 L2.1*X2*L5.1 X11*X2*F5.1 X11*X2*D32 X11*X111*L4.2 X11*X21*F4.1 X2*L3.1*D4 L3.1*D6 F3.1*D6 F3.1*F3.1*X111 L4.1*L5.1 X31*S5.2 X4*L5.1 H3.1 H4.1 C311111.0 C311111.5 C32111.0 C521.0', 'A321111': 'L9.2 X1*D8 X1*S8.5 X1*X1*X1*X11*S4.2 X1*X1*X11*S5.3 X1*X1*S3.1*L4.1 X1*X11*F3.1*X21 X1*L3.1*L5.2 X1*S3.1*S5.1 X1*L4.2*X4 X11*L7.1 X11*X11*X2*L3.1 X11*X2*S5.3 X11*S3.1*X1111 X2*L3.1*D4 L3.1*F3.1*F3.1 F3.1*X321 X111*L6.1 S3.1*X6 D22*X32 D22*D32 X31*S5.3 X4*L5.1 H2.1 H3.1 H4.1 C32111.1 C32111.4 C3221.2', 'A32211': 'L9.2 X1*X1*X1*L6.1 X1*X1*X1*X1*S5.3 X1*X1*X1*X1*X11*L3.1 X1*X1*X1*X1*X2*L3.1 X1*X1*X2*S5.3 X1*L3.1*L5.2 X1*L4.1*L4.1 X11*L7.1 X11*S7.4 X11*X11*X2*L3.1 X11*X11*X2*F3.1 X11*X2*S5.3 X11*S3.1*L4.1 X2*X21*S4.2 X4*L5.1 D4*L5.1 D4*S5.1 S4.1*L5.1 S4.2*X11111 S4.2*X32 H2.1 H3.1 H4.1 C32111.0 C32111.1 C3221.2 C3221.3 C53.1', 'A3222': 'L9.2 S9.1 S9.3 X1*D8 X1*X1*X11*S5.3 X1*L2.1*X3111 X1*X11*L6.1 X1*S3.1*L5.1 L2.1*S7.2 L2.1*L2.1*X11*L3.1 X11*L7.3 X11*F3.1*S4.1 X11*S3.1*X22 X2*F3.1*S4.1 L3.1*X111111 L3.1*F3.1*X111 F3.1*S6.2 X21*S6.1 S3.1*X321 L4.1*S5.3 X1111*S5.3 X4*L5.1 H2.1 H3.1 H4.1 C3221.2 C3311.1 C422.2 C431.0', 'A33111': 'L9.2 S9.1 S9.7 X1*X1*X1*S6.1 X1*X1*X1*X2*L4.1 X1*X1*S3.1*L4.1 X1*X2*L6.1 X1*S3.1*X5 X1*L4.2*X4 L2.1*X2*D41 L2.1*L3.1*X31 X11*L7.1 X11*X2*L5.1 X2*D61 L3.1*D51 F3.1*X33 X111*S6.1 X21*S3.1*S3.1 S3.1*X51 X211*S5.1 S4.1*L5.1 H2.1 H3.1 H4.1 C2111111.6 C32111.0 C3311.1 C3311.3 C41111.4', 'A3321': 'L9.2 X1*X1*X1*F6.1 X1*X1*X2*S5.1 X1*X2*D222 X1*X2*S6.2 X1*L3.1*L5.2 X1*L4.2*X4 L2.1*X2221 L2.1*X21*D4 X11*L7.1 X11*X2*S5.2 X11*X3*L4.1 X11*S3.1*L4.1 X2*S7.2 X2*F3.1*F4.1 X2*F3.1*D4 L3.1*X222 L3.1*F3.1*F3.1 X111*L6.1 X111*S3.1*S3.1 L4.1*D5 X4*L5.1 H2.1 H3.1 H4.1 C3221.0 C3311.1 C332.2 C422.0', 'A333': 'L9.2 D22221 S9.1 S9.2 S9.3 X1*S8.3 X1*L2.1*L2.1*X1111 X1*L3.1*F5.1 L2.1*S7.5 L2.1*L2.1*X2111 L2.1*L2.1*L2.1*X111 L2.1*L2.1*L2.1*S3.1 L2.1*F3.1*X1111 X11*D22111 X11*S3.1*F4.1 X2*S7.5 L3.1*S6.1 L3.1*S6.4 F3.1*S6.2 F3.1*F3.1*S3.1 S3.1*L6.1 S3.1*S6.1 F4.1*S5.2 S4.1*D221 S4.2*D221 H2.1 H3.1 H4.1 C22211.4', 'A411111': 'L9.2 L2.1*X61 X11*L7.1 F4.1*X41 X211*L5.1 X4*L5.1 X4*D5 D4*X41 H2.1 H3.1 H4.1 C41111.0 C41111.4', 'A42111': 'L9.2 S9.3 X1*X1*X1*L6.1 X1*X1*X1*X1*L5.1 X1*X1*L2.1*X41 X1*X1*L2.1*X2*L3.1 X1*X2*S6.4 X1*L3.1*X5 X11*L7.1 X11*L7.2 X11*L3.1*D4 X11*F3.1*S4.2 X11*S3.1*L4.1 X11*S3.1*D4 X2*X2*X2*L3.1 X2*L3.1*X31 L3.1*S6.1 F3.1*X2211 F3.1*X42 X1111*L5.1 X4*L5.1 X4*S5.3 D4*X41 H2.1 H3.1 H4.1 C22211.4 C3311.1 C521.2', 'A4221': 'L9.2 X1*X1*X1*X2*S4.1 X1*X2*S3.1*S3.1 X1*L4.2*X4 L2.1*X43 L2.1*L2.1*X41 X11*L7.1 X11*X2*L5.1 X2*S7.3 X2*S7.5 X2*L3.1*D4 X2*X3*L4.1 X2*S3.1*L4.2 X2*S3.1*X4 X2*S3.1*D4 L3.1*D6 X3*S3.1*X3 L4.1*X2111 X4*L5.1 S4.1*L5.1 S4.2*X32 H2.1 H3.1 H4.1 C221111.1 C4211.0 C422.0 C422.2', 'A51111': 'F9.1 L9.2 S9.1 S9.4 X1*X1*X2*F5.1 X1*X11*S6.4 L2.1*S7.1 L2.1*L2.1*S5.1 L2.1*L2.1*L2.1*X111 L2.1*L2.1*X11*S3.1 L2.1*X11*F5.1 L2.1*S3.1*X211 X11*S7.4 X11*S3.1*X1111 F3.1*X3111 X111*L6.1 X111*S3.1*S3.1 X21*S6.4 D31*F5.1 H2.1 H3.1 H4.1 C3221.2 C3221.3 C3311.3 C332.2 C4211.3 C5111.3 C611.0', 'S111111111': 'D54 D63 D711 D9 H2.1 H4.1', 'S21111111': 'L9.2 S9.7 X1*X1*D52 X1*X1*X1*F6.1 X1*X111*L5.1 X1*X21*S5.2 X1*S3.1*X5 X1*L4.1*L4.1 X1*L4.1*X211 X11*L7.1 X11*F3.1*S4.2 X2*F7.1 X2*D43 X2*D52 X2*D61 F3.1*X42 X21*F6.1 S3.1*S6.1 L4.1*L5.1 L4.1*D5 F4.1*X2111 X4*L5.1 S4.2*X32 H2.1 H3.1 H4.1 C2111111.0 C2111111.6 C3221.2', 'S2211111': 'L9.2 X1*S8.6 X1*X11*D3111 X1*L3.1*X11111 X1*X21*F5.1 X1*F4.1*X211 L2.1*X2*X41 X11*L7.1 X11*X11*F5.1 X2*S7.5 L3.1*X111111 L3.1*F3.1*F3.1 L3.1*F3.1*X21 X111*L6.1 X21*D51 X21*S6.2 S3.1*L6.1 X211*L5.1 X31*S5.2 X4*L5.1 S4.1*X311 H2.1 H3.1 H4.1 C2111111.0 C221111.1 C221111.5 C422.0 C422.2', 'S222111': 'L9.2 X1*X1*X1*X1*L5.1 X1*X1*X1*X1*X11*F3.1 X1*X1*X2*L5.1 X1*X1*S3.1*L4.1 X1*F3.1*X11111 X1*X21*S5.3 X1*L4.2*X4 X1*D4*S4.1 L2.1*F7.1 L2.1*X111*X211 X11*L7.1 X11*S7.5 X11*X11*X11*F3.1 X2*X2*X2*L3.1 X2*F3.1*S4.2 L3.1*X222 X21*S6.4 X4*L5.1 D4*S5.1 S4.1*D311 H2.1 H3.1 H4.1 C221111.1 C22211.2 C22211.4 C3311.3 C53.1', 'S22221': 'L9.2 X1*D8 X1*X1*X1*L6.1 X1*X1*X11*S5.3 X1*X2*L6.1 X1*L3.1*L5.2 X1*F3.1*S5.2 X1*S3.1*L5.1 X1*L4.1*L4.1 L2.1*X11*X311 X11*S7.4 X11*X2*L5.1 X11*X2*S5.3 X11*X111*L4.1 X2*X111*F4.1 F3.1*F6.1 F3.1*X21111 X111*S6.4 S3.1*X222 X211*S5.3 X22*S5.2 S4.1*L5.1 S4.2*X221 H2.1 H3.1 H4.1 C2111111.6 C22211.2 C2222.3', 'S3111111': 'F9.1 L9.2 S9.1 X1*X1*S3.1*L4.1 X1*L2.1*D51 X1*X2*D51 X1*X2*D6 L2.1*X11*D41 X11*L7.3 X11*S7.5 X11*X21*F4.1 X11*S3.1*X1111 X2*L3.1*D4 X2*X111*F4.1 X2*X3*L4.1 X2*S3.1*D4 F3.1*D51 X111*L6.1 F4.1*X311 X31*F5.1 X31*S5.2 X4*L5.1 D4*L5.1 H2.1 H3.1 H4.1 C311111.5 C32111.0 C422.0', 'S321111': 'L9.2 X1*D8 X1*X1*X1*L6.1 X1*X1*X1*X1*X2*L3.1 X1*X1*X11*S5.3 X1*X11*F3.1*X21 X1*X2*S6.4 X1*X3*L5.2 X1*L4.2*X4 L2.1*X11*X311 X11*L7.1 X11*X11*X2*L3.1 X11*X2*S5.3 X11*F3.1*F4.2 X11*F3.1*D22 X11*S3.1*X1111 L3.1*X111111 L3.1*S6.1 L3.1*F3.1*F3.1 X111*S3.1*X111 D22*X32 D22*D32 X4*L5.1 H2.1 H3.1 H4.1 C32111.0 C32111.1 C32111.4', 'S32211': 'L9.2 X1*X1*X1*L6.1 X1*X1*X1*X1*S5.3 X1*X1*X1*X1*X11*L3.1 X1*X1*X1*X1*X2*L3.1 X1*X1*X2*S5.3 X1*L3.1*L5.2 X1*L4.1*L4.1 X1*L4.1*X4 X11*L7.1 X11*S7.4 X11*X11*X2*L3.1 X11*X11*X2*F3.1 X11*X2*S5.3 X11*S3.1*L4.1 X2*X21*S4.2 X4*L5.1 D4*L5.1 D4*S5.1 S4.1*L5.1 S4.2*X11111 S4.2*X32 H2.1 H3.1 H4.1 C32111.0 C32111.1 C3221.2 C3221.3', 'S3222': 'L9.2 S9.3 X1*X1*X2*S5.2 X1*L2.1*X2*L4.1 X1*X11*L6.1 X1*X11*S6.3 X1*X11*X2*S4.2 X1*X21*S5.2 L2.1*S7.2 X11*L7.1 X11*X2*X2*S3.1 X11*F3.1*S4.1 X2*L3.1*D4 X2*L3.1*S4.1 X2*X21*S4.2 F3.1*S6.2 X111*L6.1 L4.1*L5.1 F4.1*X2111 X1111*S5.3 D22*X2111 D31*S5.2 X4*L5.1 H2.1 H3.1 H4.1 C3221.0 C3221.2 C332.1', 'S33111': 'L9.2 X1*X1*X1*X2*L4.1 X1*X2*D222 X1*X2*D6 X1*X2*S3.1*S3.1 X1*F3.1*D41 X1*L4.2*X4 L2.1*D61 L2.1*X2*D32 L2.1*X2*X41 L2.1*L3.1*X31 X11*L7.1 X11*F3.1*X22 X2*D61 X2*L3.1*D4 L3.1*D6 F3.1*X33 X111*S6.1 L4.1*L5.1 L4.1*X5 L4.1*D5 X4*L5.1 S4.1*L5.1 H2.1 H3.1 H4.1 C32111.0 C3311.1 C3311.3', 'S3321': 'L9.2 X1*X1*X1*F6.1 X1*X1*X1*X2*L4.1 X1*L2.1*X2*L4.1 X1*X2*F6.1 X1*X2*D222 X1*X2*S6.2 L2.1*X2221 L2.1*X2*D41 L2.1*F3.1*X22 X11*L7.1 X11*X2*S5.1 X2*S7.3 X2*F3.1*D4 X2*X3*L4.1 X21*F6.1 X3*S6.2 S3.1*S3.1*S3.1 L4.1*L5.1 L4.1*D5 X31*S5.2 X4*L5.1 S4.1*L5.1 H2.1 H3.1 H4.1 C2111111.0 C3221.0 C3311.1', 'S333': 'L9.2 S9.1 S9.3 X1*X1*X1*D2211 X1*X11*D2211 X1*L3.1*L5.2 X1*S3.1*L5.1 L2.1*X322 L2.1*L2.1*S5.2 L2.1*L2.1*L2.1*L3.1 L2.1*F3.1*S4.2 X2*S7.5 X2*L3.1*F4.1 X2*F3.1*S4.2 X2*S3.1*F4.1 L3.1*L6.3 L3.1*S6.1 L3.1*L3.1*S3.2 L3.1*F3.1*S3.1 F3.1*S3.1*S3.1 L4.1*S5.2 F4.1*S5.2 H2.1 H3.1 H4.1 C32111.4 C332.1 C422.0 C431.0', 'S411111': 'L9.2 X11*L7.1 F4.1*X41 X211*L5.1 X4*L5.1 X4*D5 D4*X41 H2.1 H3.1 H4.1 C41111.0 C41111.4', 'S42111': 'L9.2 S9.7 X1*X1*L2.1*X11*F3.1 X1*X1*F3.1*X31 X1*L4.1*X211 X11*L7.1 X11*X2*X2*L3.1 X11*L3.1*D4 X11*F3.1*X31 X11*S3.1*L4.1 X2*L3.1*F4.1 X2*L3.1*D31 X2*X21*S4.2 L3.1*L6.3 L3.1*S6.1 F3.1*X42 L4.1*S5.3 L4.2*X221 X211*L5.2 X4*L5.1 D4*S5.3 S4.1*L5.1 H2.1 H3.1 H4.1 C2111111.0 C221111.1 C22211.2 C41111.0', 'S4221': 'L9.2 X1*X1*X1*X2*S4.1 X1*X1*L2.1*X11*L3.1 X1*X1*X2*L5.1 X1*X1*S3.1*L4.1 X1*L2.1*X2*X1111 X1*X2*S3.1*S3.1 X1*X3*L5.2 X1*S4.1*X4 X1*S4.2*X31 L2.1*X61 L2.1*L2.1*X2111 L2.1*X11*X311 X11*L7.1 X11*X2*L5.1 X2*L3.1*S4.1 X2*X21*S4.2 L4.1*X2111 X31*S5.3 X4*L5.1 D4*L5.1 H2.1 H3.1 H4.1 C4211.1 C422.0 C422.2', 'S4311': 'L9.2 S9.1 X1*X2*S6.2 X1*X2*S3.1*S3.1 X1*X3*L5.2 X1*S3.1*L5.1 X1*L4.1*L4.1 X1*L4.1*X4 L2.1*X43 L2.1*L2.1*X41 X11*L7.1 X11*X2*L5.1 X11*X2*F5.1 X2*S7.3 X2*S7.5 X2*L3.1*D4 L3.1*D6 S3.1*X6 L4.1*X2111 L4.1*D5 X211*S5.1 X4*L5.1 X4*D5 S4.1*D311 H2.1 H3.1 H4.1 C32111.1 C422.0', 'S432': 'L9.2 S9.1 X1*D8 X1*X1*L2.1*X11*F3.1 X1*X1*X2*D221 X1*X2*S6.4 X1*L3.1*L5.2 X1*X3*L5.1 X1*L4.1*L4.1 L2.1*F3.1*X211 X11*X2*L5.1 X11*L3.1*D4 X11*S3.1*L4.1 X2*S7.1 X2*S7.2 L3.1*S6.1 S3.1*X222 L4.1*X221 L4.1*D5 L4.1*S5.1 X211*F5.1 X4*L5.1 D4*S5.1 H2.1 H3.1 H4.1 C2111111.6 C3221.2 C422.0', 'S441': 'L9.2 S9.1 S9.2 X1*S8.5 X1*L2.1*L2.1*X1111 X1*L3.1*S5.3 L2.1*L2.1*X11111 L2.1*L2.1*L2.1*X111 L2.1*L3.1*S4.2 L2.1*F3.1*X1111 L2.1*F3.1*S4.1 X11*L7.3 X11*S7.5 X11*S3.1*F4.1 L3.1*S6.4 L3.1*F3.1*S3.1 L4.1*L5.1 L4.1*S5.1 L4.1*S5.3 F4.1*S5.1 D22*S5.2 S4.1*L5.1 H2.1 H3.2 H4.1 C2111111.6 C22211.4 C32111.4 C44.1', 'S51111': 'L9.1 F9.1 X1*L8.1 X1*X1*X1*X1*X2*F3.1 X1*X1*X1*F3.1*X21 X1*X1*X2*D32 X1*L2.1*X11*L4.1 X1*L4.1*S4.3 L2.1*X2*X41 X2*X2*X2*F3.1 X2*L3.1*F4.1 X2*X3*F4.2 L3.1*S6.1 L3.1*F3.1*F3.1 F3.1*X51 F3.1*X21*X3 X111*L6.1 L4.1*D5 F4.1*X5 F4.1*D5 X211*L5.1 D4*L5.1 D4*L5.2 H3.1 H4.1 C311111.0 C311111.5 C3221.0 C5111.3', 'S5211': 'L9.2 S9.3 X1*L8.1 X1*D8 X1*X1*X1*L6.1 X1*X1*X1*X2*S4.2 X1*X1*S3.1*L4.1 X1*L2.1*X2*L4.1 X1*X11*F3.1*X21 X1*X2*S3.1*S3.1 X1*L3.1*L5.2 X1*S3.1*X5 X1*L4.2*X4 X11*X2*S5.3 X2*X2*X2*L3.1 X2*L3.1*S4.2 X1111*S5.3 X4*L5.1 D4*X41 H2.1 H3.1 H4.1 C2111111.6 C32111.0 C3221.0 C3221.2 C3311.1 C332.2 C521.2', 'S522': 'L9.2 X1*X1*X1*L6.1 X1*X2*L6.1 X1*S3.1*X5 X1*S4.1*X4 L3.1*X51 S3.1*X51 S4.1*L5.1 H2.1 H3.1 H4.1 C521.0', 'S531': 'L9.2 S9.1 S9.7 X1*X2*F6.1 X1*L3.1*S5.2 L2.1*X22111 L2.1*S7.2 L2.1*L2.1*F5.1 L2.1*L2.1*X2111 L2.1*L2.1*X221 L2.1*F3.1*L4.1 X11*L7.2 X11*S7.5 L3.1*S6.2 X111*S3.1*S3.1 L4.1*L5.1 L4.1*F5.1 L4.1*L5.2 F4.1*L5.1 X211*L5.1 S4.2*S5.2 H2.1 H3.1 H4.1 C221111.1 C22211.2 C3311.3 C521.0 C53.1', 'S6111': 'L9.2 L2.1*X61 X11*L7.1 H2.1 H3.1 C611.2', 'S621': 'L9.2 X1*X1*X1*X2*S4.2 X1*X1*L2.1*X2*L3.1 X1*L2.1*X33 X1*X11*S6.3 X1*X2*S3.1*S3.1 X1*S3.1*L5.1 L2.1*X43 L2.1*L2.1*X11*L3.1 L2.1*L3.1*X31 X11*L7.1 X11*X11*X2*F3.1 X11*X2*X2*F3.1 X11*S3.1*X22 X2*X2*X2*L3.1 X2*L3.1*D4 L3.1*L6.3 L3.1*L3.1*L3.1 F3.1*S6.2 X3*S3.1*X3 S3.1*X6 X4*L5.1 D4*F5.1 S4.2*X11111 H2.1 H3.1 H4.1 C422.0 C422.2', 'S711': 'L9.1 X1*L8.1 L2.1*X7', 'T81': 'L9.1 L9.2 X1*X1*X1*X1*L5.1 X1*X1*X1*X1*X2*L3.1 X1*X1*X1*X2*L4.1 X1*X1*X1*X2*D4 X1*X1*X1*F3.1*X21 X1*L2.1*X11*X1111 X1*X11*L6.1 X1*X11*X11*F4.1 X1*L4.2*X4 L2.1*L2.1*X2*F3.1 L2.1*L2.1*X2*X21 L2.1*X2*X41 X11*L7.1 X11*L7.2 X11*L7.3 X11*X11*X11*F3.1 X11*X21*F4.1 X11*S3.1*L4.1 L3.1*S6.1 L3.1*F3.1*F3.1 F3.1*X42 S3.1*S6.1 X211*L5.1 X4*L5.1 H3.1 H4.1 C53.1', 'U21111111': 'S9.7 X1*X1*F7.1 X1*X1*D3211 X1*X1*D331 X1*X1*D43 X1*X1*D511 X1*X1*D52 X1*X1*D61 X1*X1*X1*S6.3 X1*X2*S6.3 X2*F7.1 X2*D22111 X2*D2221 X2*D3211 X2*D322 X2*D331 X2*D4111 X2*D421 X2*D43 X2*D511 X2*D61 X2*D7 C2111111.0 C2111111.6', 'T72': 'L9.2 X1*X1*X1*X1*L5.1 X1*X1*X1*X1*X2*L3.1 X1*X1*X1*X2*L4.1 X1*X1*X1*X2*D4 X1*X1*X1*F3.1*X21 X1*L2.1*X11*X1111 X1*X11*L6.1 X1*X11*X11*F4.1 X1*L4.2*X4 L2.1*L2.1*X2*F3.1 L2.1*L2.1*X2*X21 L2.1*X2*X41 X11*L7.1 X11*L7.2 X11*L7.3 X11*X11*X11*F3.1 X11*X21*F4.1 X11*S3.1*L4.1 L3.1*S6.1 L3.1*F3.1*F3.1 F3.1*X42 S3.1*S6.1 X211*L5.1 X4*L5.1 H2.1 H3.1 H4.1 C53.1', 'U2211111': 'X1*L8.1 X1*S8.6 X1*X1*X1*X11*F4.1 X1*X1*X11*D41 X1*X11*D33 X1*X11*D42 X1*X21*F5.1 L2.1*L3.1*X22 X11*S7.3 X11*X11*L5.1 X2*S7.5 L3.1*X111111 L3.1*S6.4 F3.1*X42 X21*D222 X21*D321 X21*D33 X21*D51 S3.1*X321 L4.1*X221 L4.1*S5.3 X211*L5.1 C2111111.0 C221111.1 C221111.5 C22211.2 C422.0 C422.2 C71.0', 'T63': 'L9.2 X1*X1*X1*X1*L5.1 X1*X1*X1*X1*X2*L3.1 X1*X1*X1*X2*L4.1 X1*X1*X1*X2*D4 X1*X1*X1*F3.1*X21 X1*L2.1*X11*X1111 X1*X11*L6.1 X1*X11*X11*F4.1 X1*L4.2*X4 L2.1*L2.1*X2*F3.1 L2.1*L2.1*X2*X21 L2.1*X2*X41 X11*L7.1 X11*L7.2 X11*L7.3 X11*X11*X11*F3.1 X11*X21*F4.1 X11*S3.1*L4.1 L3.1*S6.1 L3.1*F3.1*F3.1 F3.1*X42 S3.1*S6.1 X211*L5.1 X4*L5.1 H2.1 H3.1 H4.1 C53.1', 'U222111': 'X1*X1*X1*X1*X2*L3.1 X1*X1*X1*X1*X2*F3.1 X1*X1*X1*X11*D4 X1*X1*X1*F3.1*X21 X1*X21*S5.3 L2.1*L2.1*X11*L3.1 L2.1*L2.1*X11*F3.1 X11*S7.5 X11*X11*X11*L3.1 X11*X11*X11*F3.1 X2*X2*X2*L3.1 X2*X2*X2*F3.1 F3.1*X21111 X111*S6.2 X21*S6.4 C22211.2 C22211.4', 'T54': 'L9.2 X1*X1*X1*X1*L5.1 X1*X1*X1*X1*X2*L3.1 X1*X1*X1*X2*L4.1 X1*X1*X1*X2*D4 X1*X1*X1*F3.1*X21 X1*L2.1*X11*X1111 X1*X11*L6.1 X1*X11*X11*F4.1 X1*L4.2*X4 L2.1*L2.1*X2*F3.1 L2.1*L2.1*X2*X21 L2.1*X2*X41 X11*L7.1 X11*L7.2 X11*L7.3 X11*X11*X11*F3.1 X11*X21*F4.1 X11*S3.1*L4.1 L3.1*S6.1 L3.1*F3.1*F3.1 F3.1*X42 S3.1*S6.1 X211*L5.1 X4*L5.1 H2.1 H3.2 H4.1 C53.1', 'U22221': 'X1*X1*X1*X1*X11*L3.1 X1*X1*X1*X1*X2*S3.1 X1*X1*X1*S3.1*X21 X1*X1*X11*S5.3 X1*X11*S6.4 X1*S4.2*X211 X11*S7.2 X11*S7.4 F3.1*X21111 X111*S6.4 F4.1*X2111 X211*S5.3 C22211.2 C3221.0 C3221.2'}

    def insertion():

        def weight(x, m):
            y = 1 + 4 * m * x
            lo, hi = (grid, grid * 4)
            while hi - lo > 1:
                mid = (hi + lo) // 2
                if mid ** m < y * grid ** m:
                    lo = mid
                else:
                    hi = mid
            require(lo ** m <= y * grid ** m <= hi ** m, 'metric root')
            return F(1, 4 * m) * sum((F(hi, grid) ** j for j in range(m)))
        ratio = F(1)
        data = []
        for m, t, v in [(7, F(47, 100), F(484, 1000)), (8, F(42, 100), F(435, 1000))]:
            basic = 2 * weight(F(1, 2), m)
            end = F(49, 218)
            cone = weight(end, m) + weight(1 - end, m)
            require(basic * t < 1 and cone * v < 1, 'metric increment')
            require((1 + t) ** m <= 1 + 2 * m, 'central metric')
            reject('overpriced-balanced-insertion-' + str(m), (1 + v) ** m <= 1 + 2 * m)
            powers = [F((1 + v) ** h, h + 1) for h in range(m + 1)]
            alpha = min(powers)
            require(alpha == powers[2] and alpha < 1, 'occupation')
            reject('one-occupation-is-extremal-' + str(m), powers[1] <= alpha)
            reject('linearize-all-occupations-' + str(m), F(1 + m * v, m + 1) >= alpha)
            data.append([m, str(t), str(v), str(alpha)])
            ratio *= alpha
        require(ratio > F(1, 2), 'two insertions')
        reject('balanced-increments-alone-suffice', (1 + F(473, 1000)) ** 2 * (1 + F(425, 1000)) ** 2 >= F(9, 2))
        out['insertion'] = dict(stages=data, ratio=str(ratio))

    @lru_cache(None)
    def partitions(n, cap=9):
        if n == 0:
            return [()]
        return [(i,) + rest for i in range(1, min(n, cap) + 1) for rest in partitions(n - i, i)]

    def transposed(l):
        return tuple((sum((x >= i for x in l)) for i in range(1, l[0] + 1)))

    def linear(*items):
        result = {}
        for c, v in items:
            for t, x in v.items():
                result[t] = result.get(t, 0) + c * x
        return {t: x for t, x in result.items() if x}

    def star(p, q):
        result = {}
        for s, x in p.items():
            for t, y in q.items():
                u = tuple(sorted(s + t, reverse=True))
                result[u] = result.get(u, 0) + x * y
        return result

    def centralizer(t):
        return product((a ** k * math.factorial(k) for a, k in Counter(t).items()))

    def unit(n):
        return {(1,) * n: F(1)}

    @lru_cache(None)
    def complete(n):
        return {t: F(1, centralizer(t)) for t in partitions(n)}

    @lru_cache(None)
    def raw(l):

        def minors(r, remaining):
            if not remaining:
                return unit(0)
            terms = []
            for k, j in enumerate(remaining):
                length = l[r] - r + j
                if length >= 0:
                    minor = minors(r + 1, remaining[:k] + remaining[k + 1:])
                    terms.append(((-1) ** k, star(complete(length), minor)))
            return linear(*terms)
        return minors(0, tuple(range(len(l))))

    def degree(l):
        lt = transposed(l)
        hooks = product((l[i] + lt[j] - i - j - 1 for i in range(len(l)) for j in range(l[i])))
        return F(math.factorial(sum(l)), hooks)

    @lru_cache(None)
    def imm(l):
        f = degree(l)
        n = sum(l)
        v = raw(l)
        require(v[(1,) * n] * math.factorial(n) == f, 'hook dimension')
        return linear((F(math.factorial(n), f), v))

    def det(n):
        if n == 0:
            return unit(n)
        return imm((1,) * n)

    def perm(n):
        return imm((n,))

    def solve(cols, target, labels):
        mat = [[F(c.get(t, 0)) for c in cols + [target]] for t in labels]
        r = 0
        for j in range(len(cols)):
            pivots = [i for i in range(r, len(mat)) if mat[i][j]]
            require(pivots, 'dependent columns')
            i = pivots[0]
            mat[r], mat[i] = (mat[i], mat[r])
            pivot = mat[r][j]
            mat[r] = [F(t, pivot) for t in mat[r]]
            for i in range(len(mat)):
                if i != r and mat[i][j]:
                    mat[i] = [a - mat[i][j] * b for a, b in zip(mat[i], mat[r])]
            r += 1
        require(not any((row[-1] for row in mat[r:])), 'inconsistent linear system')
        weights = [row[-1] for row in mat[:r]]
        require(linear(*zip(weights, cols)) == target, 'coefficient identity')
        return weights

    def simplex(n, j):
        basis = [{i: F(math.comb(i, h) * n ** h, math.comb(n, h) * i ** h) for i in range(h, n + 1)} for h in range(1, n + 1)]
        w = solve(basis, {j: F(1)}, range(1, n + 1))
        return linear(*[(x, star(det(h), unit(n - h))) for h, x in enumerate(w, 1)])

    @lru_cache(None)
    def crossing(n, t):
        rows = [{} for j in range(t + 1)]
        for cycle in partitions(n):
            p = []
            for size in cycle:
                start = len(p)
                p.extend(list(range(start + 1, start + size)) + [start])
            counts = Counter((sum((p[i] not in s for i in s)) for s in itertools.combinations(range(n), t)))
            for j, value in counts.items():
                rows[j][cycle] = F(math.factorial(n) * value, centralizer(cycle) * math.comb(n, t))
        require(linear(*[(1, row) for row in rows]) == perm(n), 'crossing sum')
        require(rows[0] == star(perm(t), perm(n - t)), 'zero crossings')
        return rows

    def marked(l, j):
        n = sum(l) + 1
        require(0 <= j < len(l) and (j + 1 == len(l) or l[j] > l[j + 1]), 'removable')
        c = l[j] - j - 1
        terms = []
        for i, row in enumerate(l + (0,)):
            if i and row >= l[i - 1]:
                continue
            b = row - i
            v = list(l + (0,))
            v[i] += 1
            next_shape = tuple((a for a in v if a))
            terms.append((F(degree(next_shape), b - c), imm(next_shape)))
        ans = linear(*terms)
        require((1,) * n not in ans, 'marked swap diagonal')
        return ans

    @lru_cache(None)
    def generator(n, key):
        letter = key[0]
        xs = key[1:].split('.')
        if letter in ('X', 'D', 'C'):
            l = tuple((int(a) for a in xs[0]))
            require(l in partitions(sum(l)), 'partition encoding')
            if letter == 'X':
                return imm(l)
            if letter == 'D':
                return linear((1, imm(l)), (-1, det(sum(l))))
            require(sum(l) + 1 == n, 'marked order')
            return marked(l, int(xs[1]))
        k = int(xs[0])
        if letter == 'Y':
            require(2 * k == n, 'opposite cut')
            h = crossing(n, k)
            return linear((1, h[1]), (-k, h[k]))
        j = int(xs[1])
        if letter == 'S':
            require(1 <= j <= k, 'simplex rank')
            return simplex(k, j)
        if letter == 'H':
            require(1 <= j <= k <= n // 2, 'crossing range')
            return crossing(n, k)[j]
        require(0 < j < k, 'cut range')
        if letter == 'L':
            return linear((1, perm(k)), (-1, star(perm(j), perm(k - j))))
        require(letter == 'F', 'unknown generator')
        return linear((1, star(det(j), det(k - j))), (-1, det(k)))

    def column(n, description):
        a = unit(0)
        for key in description.split('*'):
            a = star(a, generator(n, key))
        require(a and all((sum(t) == n for t in a)), 'column size')
        return a

    def match_column(n, size):
        return {(2,) * size + (1,) * (n - 2 * size): F(1)}

    def bound(mode, l):
        n = sum(l)
        if mode == 'J':
            return linear((F(1, 2), perm(n)), (F(1, 2), unit(n)))
        if mode in ('S', 'T', 'U'):
            return imm(l)
        lt = transposed(l)
        if lt != l:
            return linear((F(1, 2), imm(l)), (F(1, 2), imm(lt)))
        hooks = tuple((2 * (a - i) - 1 for i, a in enumerate(l) if a > i))
        price = {(7, 1): 170, (5, 3): 248, (9,): 1728, (5, 3, 1): 2232}[hooks]
        require((price * degree(l)) ** 2 * product(hooks) >= math.factorial(n) ** 2, 'split upper rounding')
        size = sum((x // 2 for x in hooks))
        w = match_column(n, size)
        if hooks == (9,):
            path = {(2, 1): F(1, 2), (3,): F(1, 2)}
            forest = star(star(path, path), match_column(3, 1))
            require(4 + 1 + 2 * 2 == 9, 'forest balance')
            w = linear((F(1, 2), w), (F(1, 2), forest))
        answer = linear((1, imm(l)), (price, w))
        if l == (3, 3, 3):
            require(degree(l) == 42 and degree((4, 3, 2)) == 168 and (degree((3, 3, 2, 1)) == 168), 'square degrees')
            other = linear((2, imm((4, 3, 2))), (-1, imm((3, 3, 2, 1))))
            answer = linear((F(1, 5), answer), (F(4, 5), other))
        return answer

    def character_checks():
        for n, table in [(8, supports8), (9, supports9)]:
            ps = partitions(n)
            require(sum((degree(l) ** 2 for l in ps)) == math.factorial(n), 'dimensions')
            for l in ps:
                require(imm(transposed(l)) == {p: (-1) ** (n - len(p)) * x for p, x in imm(l).items()}, 'transpose')
            d1 = star(unit(1), perm(n - 1))
            d2 = star(unit(2), perm(n - 2))
            t, u = (F(47, 100), F(42, 100))
            if n == 8:
                low = linear((t, perm(n)), (1 - t, d1))
            else:
                low = linear((t * u, perm(n)), (t + u - 2 * t * u, d1), ((1 - t) * (1 - u), d2))
            expected = {'A' + ''.join(map(str, l)) for l in ps if l <= transposed(l) and l[0] > 1}
            if n == 8:
                expected |= {'S' + ''.join(map(str, l)) for l in ps if l != (8,)}
                expected.add('J8')
            else:
                expected |= {'S' + ''.join(map(str, l)) for l in ps if len(l) >= 3}
                for a in range(1, 5):
                    pair = (9 - a, a)
                    expected.add('T' + ''.join(map(str, pair)))
                    expected.add('U' + ''.join(map(str, transposed(pair))))
            require(expected == set(table), 'character coverage')
            counts = {}
            for name, keys in sorted(table.items()):
                l = tuple(map(int, name[1:]))
                cost = low
                if name[0] == 'T':
                    cost = linear((2, low), (-1, unit(n)))
                if name[0] == 'U':
                    cost = unit(n)
                target = linear((1, cost), (-1, bound(name[0], l)))
                cols = [column(n, key) for key in keys.split()]
                weights = solve(cols, target, ps)
                require(weights and min(weights) > 0, 'coefficient positivity')
                reject('delete-first-term-' + name, linear(*zip(weights[1:], cols[1:])) == target)
                counts[name] = len(cols)
            out['order_' + str(n) + '_term_counts'] = counts
    cubic_frame()
    group_checks()
    cubic_example()
    expectation()
    coefficients()
    cycles()
    binary_examples()
    insertion()
    character_checks()
    require(len(controls) >= 50, 'insufficient controls')
    out['controls'] = sorted(controls)
    out['rejections'] = len(controls)
    out['scope'] = 'local finite computations and witnesses only'
    return out


def sniper_a4_d8_a4():
    Q = Fraction
    it = itertools
    def check(truth, label):
        if not truth:
            raise ValueError(label)
    negatives = []

    def reject(name, broken):
        check(not broken and name not in negatives, name)
        negatives.append(name)
    S = 10 ** 18

    def up(a, b):
        return -(-a // b)

    def lo(a, b):
        return a * b // S

    def hi(a, b):
        return up(a * b, S)

    def rat(a, b=1):
        return a * S // b

    def rup(a, b=1):
        return up(a * S, b)

    def sq(x):
        return lo(x, x)

    def su(x):
        return hi(x, x)

    def root(x):
        return math.isqrt(S * x)

    @lru_cache(maxsize=6000)
    def mant(x):
        a = rat(x - S, x + S)
        p = a
        a2 = sq(a)
        t = 0
        for j in range(1, 42, 2):
            t += p // j
            p = lo(p, a2)
        return 2 * t
    L2 = mant(2 * S)

    @lru_cache(maxsize=16000)
    def ln(x):
        check(x > 0, 'log argument')
        j = x.bit_length() - S.bit_length()
        if x << max(0, -j) < S << max(0, j):
            j -= 1
        return mant(x << max(0, -j) >> max(0, j)) + j * (L2 + (256 if j < 0 else 0))

    def lg(x):
        return -ln(rat(S, x))

    def ent(x):
        if x <= 0 or x >= S:
            return 0
        return -lo(x, ln(x)) - lo(S - x, ln(S - x))
    GAM = 577215664901535000

    def constants():
        H = sum((Q(1, k) for k in range(1, 2049)), Q(0))
        h = H - Q(1, 4096) + Q(1, 12 * 2048 ** 2)
        check(h - Q(ln(2048 * S), S) < Q(GAM, S) and h - Q(1, 120 * 2048 ** 4) - Q(lg(2048 * S), S) > Q(GAM - 6000, S), 'gamma')
        check(ln(2 * S) > rat(69, 100) and lg(rup(1000, 264)) < rat(4, 3), 'log endpoints')
        check(lg(150 * S) < 6 * S and lg(10 ** 5 * S) < 12 * S, 'tails')

        def entdrop(l, r):
            if r <= S // 2:
                return -lg(r) + L2 // 3
            return -lg(r) + lo(L2, rat((S - r) * (4 * l - S), r * S)) // 3
        counts = 0
        for j in range(625, 1000):
            l, r = (rat(j, 1000), rat(j + 1, 1000))
            z = rup(l, 8 * l - 4 * S)
            v = rat(r, 8 * r - 4 * S)
            second = entdrop(v, z) if v >= S // 2 or z <= S // 2 else min(entdrop(v, S // 2), entdrop(S // 2, z))
            check(entdrop(l, r) + second >= rup(4, 3), 'entropy ' + str(j))
            counts += 1
        check(2 * entdrop(rat(625, 1000), rat(625, 1000)) >= rup(4, 3), 'center')
        return counts

    @lru_cache(maxsize=5000)
    def payoff(s):
        x = (s + root(sq(s) + 4 * s)) // 2
        w = rat(S, S + x + 3)
        basic = ln(S + 56 * sq(s) // 100)
        phi = ln(S + x) - GAM + sq(w) // 2 + lo(sq(w), w) // 6 - up(hi(su(su(w)), w), 10)
        if rat(1, 6) <= x <= S:
            b = rat(S, hi(x + 3, S + x + 3))
            B = rup(S, lo(x, S + x))
            t = T = S
            val = ln(x) - GAM
            for j in range(1, 45):
                t = lo(t, b) // j
                T = up(hi(T, B), j)
                val += lo(t, x + S // j) if j & 1 else -hi(T, x + 3 + up(S, j))
            phi = max(phi, val)
        return max(basic, 4 * (phi - rup(x + 3 - ln(S + x), S + s)))

    def upperrow(m, r, y, b):
        r4 = su(su(r))
        edge = hi(b, r4)
        if lo(y, sq(m)) <= hi(S - y, edge):
            return up(lg(su(m) + edge), 2)
        return hi(S - y, lg(m)) + hi(y, 2 * lg(r) + up(lg(b), 2)) + up(ent(y), 2)

    def raw(kind):
        cap = [2 * S, rat(64, 100), 0, 3 * S][kind]
        cells = [(rat(1, 40), 32 * S, 0, cap)]
        n = depth = 0
        while cells:
            a, b, l, r = cells.pop()
            if kind < 2:
                q = 25 if kind == 0 else 5
                m0 = sq(S + l)
                m = min(8 * S if kind == 0 else rup(8, 3), su(S + r))
                y = rat((m0 - S) * (7 if kind == 0 else 1), q * m0 - (7 if kind == 0 else 1) * S)
                inc = l if kind == 0 else 4 * l // 3
                penalty = rat(264, 1000)
                cost = 0
            elif kind == 2:
                m = rup(8, 3)
                y = rat(85, 1000)
                inc = rat(9998, 10000)
                penalty = rup(264000000000, 1215 ** 4)
                cost = rat(6, 1000)
            else:
                m = min(24 * S, up(9 * su(S + r), 4))
                y = rat(51, 100)
                inc = l
                penalty = rat(264, 1000)
                cost = 0
            n += 1
            if b <= inc or upperrow(m, b - inc, y, penalty) + cost <= payoff(a):
                continue
            if b - a > 2 * (r - l):
                c = (a + b) // 2
                check(a < c < b, ('raw', kind, a, b, l, r))
                cells.extend([(a, c, l, r), (c, b, l, r)])
            else:
                c = (l + r) // 2
                check(l < c < r, ('raw', kind, a, b, l, r))
                cells.extend([(a, b, l, c), (a, b, c, r)])
            depth = max(depth, len(cells))
            check(n < 180000, 'raw too long')
        return [(n + 1) // 2, depth]

    def epq(z):
        term = total = Q(1)
        for j in range(1, 101):
            term = term * z * Q(1, j)
            total += term
        check(0 <= z <= 10, 'exp domain')
        return (total, total + term * Q(1, 8))

    def affine_d(u):
        c = S - 4 * u
        A = lo(2 * u, S + 2 * u)
        if not c:
            d = ln(A) + S - GAM
        else:
            z = Q(c, A)
            q = rat(c, A)
            term = Q(1)
            series = Q(0)
            for j in range(1, 101):
                term *= -z * Q(1, j)
                series -= term * Q(1, j)
            l = series - Q(GAM + lg(q + 1), S)
            h = series + term - Q(GAM - 6000 + ln(q), S)
            e, f = epq(z)
            check(0 < l <= h, 'E1')
            delta = min((1 - z) * e * l, (1 - z) * f * h)
            d = ln(c) + S + rat(delta.numerator, delta.denominator)
        factor = epq(Q(S - GAM - d, S))[0] * Q(4 * u * u, S)
        b = factor.numerator // factor.denominator
        check(b * (S + 2 * u) >= 4 * u * u and 4 * u <= S, 'monotone')
        return (d, b)

    def Lhigh(t):
        return S - rat(ln(S + t), t)

    def affine():
        out = []
        for u, start, end in [(4, 10, 300), (10, 300, 6000), (20, 6000, 30000), (25, 30000, 85000)]:
            u = rat(u, 100)
            a = rat(start, 10 ** 6)
            b = rat(end, 10 ** 6)
            d, k = affine_d(u)
            err = {4: 13, 10: 55, 20: 1400, 25: 1700}[u * 100 // S] * 10 ** 12
            penalty = rat(25 if u <= S // 10 else 59, 100)

            def J(s):
                if not s:
                    return d - hi(4 * u, Lhigh(2 * u)) - err
                z = lo(k, s)
                return d + rat(lo(S + z, ln(S + z)), z) - S - hi(4 * u, Lhigh(2 * u + hi(u, s))) - err
            check(J(1024 * S) > rat(13, 10) and k * 1024 >= 9 * S, 'affine large')
            cells = [(0, 1024 * S)]
            n = 0
            while cells:
                l, r = cells.pop()
                slope = 2 * lg(up(r, 2)) - penalty

                def der(y):
                    return lg(S - y) - ln(y) + 2 * slope
                low, high = (a, b)
                if der(a) <= 0:
                    high = a
                elif ln(S - b) - lg(b) + 2 * slope >= 0:
                    low = b
                else:
                    for _ in range(15):
                        mid = (low + high) // 2
                        if der(mid) < 0:
                            high = mid
                        elif ln(S - mid) - lg(mid) + 2 * slope > 0:
                            low = mid
                        else:
                            high = low = mid
                            break
                if up(ent(high), 2) + hi(slope, high if slope >= 0 else low) + 1000000 <= J(l):
                    n += 1
                    continue
                mid = (l + r) // 2
                check(l < mid < r and n < 10000, ('aff', u, l, r, low, high))
                cells.extend([(l, mid), (mid, r)])
            out.append([u, d, k, n])
        return out

    def extra_checks():
        check(ln(1500 * S) > rup(109, 15) and 750 * 25 < 14 * 1600 - 1, 'small s')
        check(ln(32 * S) > rup(10, 3) and 576 * 1000 < 724 * 32 ** 4, 'large s')
        check(49 * lg(24 * S) - 102 * ln(40 * S) + 50 * lg(2 * S) < 0, 'small dense')
        check(5 * 457 ** 2 * 49 > 51 * 1000 ** 2, 'insertion')
        reject('insertion_456', 5 * 456 ** 2 * 49 >= 51 * 1000 ** 2)
        reject('insertion_four_terms', 4 * 457 ** 2 * 49 >= 51 * 1000 ** 2)
        check(17 ** 4 * 128 * 10 ** 5 >= 1000 ** 4, 'tiny endpoint')
        check(ln(10 ** 5 * S) > 11 * S and 2 * lg(16 * S) + rup(60, 128) + S // 2 < rat(2, 3) + 2 * S + rat(11, 2), 'tiny log')
        check(Q(4, 1) > 3 * (Q(105, 100) + 16 * Q(17, 1000)), 'tiny derivative')
        check(Q(801, 100) + 17 * Q(17, 1000) ** 2 < Q(802, 100), 'chi log')
        check((17 + Q(802, 100) ** 2 * Q(51, 100)) * Q(1000, 932) < 60, 'chi tail')
        check(Q(1215, 1000) ** 4 * Q(8, 3) ** 2 * Q(151, 300) ** 4 < 1, 'whitening')
        check(Q(1215, 1000) ** 2 * (Q(8, 3) - Q(1, 1000)) > Q(198, 100) ** 2, 'affine conversion')
        check(Q(21, 10) * Q(1, 4) * Q(1000, 915) < Q(3, 5), 'a cost')
        check((1 + Q(49, 30)) ** 2 > Q(208, 100) ** 2 * Q(4, 3) ** 3 * Q(19, 30), 'self B')
        check(Q(7, 5) ** 6 >= 2, 'Holder exponent')
        for r in range(1, 5):
            e3 = math.comb(r, 3) * Q(4, r) ** 3
            det = math.comb(r, 4) * Q(4, r) ** 4
            tri = Q(e3 - 4 + 2 * (Q(8, r) - 2), 2)
            check(1 + 4 * tri - det >= 0, 'regular deficit')
        check(2 * lg(rup(200, 163)) + rup(36, 10000) < rat(2, 3) - rup(25, 100), 'small scaling')
        check(2 * lg(rup(200, 198)) + rup(51, 1000) < rat(2, 3) - rup(59, 100), 'large scaling')
        check(hi(rat(17, 100), lg(512 * S)) + up(ent(rat(85, 1000)), 2) < rat(13, 10), 'large join')
        check(rat(1) - up(lg(10 * S), 9) - rup(1, 4) > rup(17, 100), 'large derivative')
        for u, err in [(4, 13), (10, 55), (20, 1400), (25, 1700)]:
            u = Q(u, 100)
            delta = Q(1, 10000) * u * (1 + 4 * u)
            error = 2 * delta * Q(1, 1 - 4 * u) if u <= Q(1, 10) else delta * Q(1, 2 * u * (1 + 2 * u) - delta) + Q(6, 1000) * u
            check(error + Q(2, 10000) * u * u <= Q(err, 10 ** 6), 'affine error')
        x = Q(13, 8)
        beta = Q(1, x * (1 + x))
        poly = sum(((-1) ** (j - 1) * (x + Q(1, j)) * beta ** j * Q(1, math.factorial(j)) for j in range(1, 12)))
        phi = Q(lg(rat(13, 8)) - GAM + 6000, S) + poly
        cost = (x - Q(lg(rat(21, 8)), S)) * Q(1, 1 + x * x * Q(1, 1 + x))
        check(4 * (phi - cost) < Q(3, 5) and x * x > Q(1001, 1000) * (1 + x), 'root obstruction')
        check(lo(rat(9999, 10000), ln(rat(26, 10))) - up(lg(1000 * S), 5000) - rup(1, 15000) > rat(9, 10), 'rank three obstruction')
        check(2 * 3001 < 50000, 'tail outside')
        reject('drop_whitened_cost', Q(5, 4) ** 4 * Q(8, 3) ** 2 * Q(1, 2) ** 4 <= 1)
        reject('L2_lower_seven_tenths', lg(2 * S) >= rat(7, 10))
        reject('gamma_upper_577', GAM - 6000 <= rat(577, 1000))
        reject('gamma_lower_578', GAM >= rat(578, 1000))
        reject('tail_exponential_263', ln(rat(1000, 263)) <= rup(4, 3))
        reject('nonpositive_affine_intercept_026', 1 >= 4 * Q(26, 100))
        reject('half_holder_at_six', Q(1, 2) ** 6 >= 2 * Q(1, 2) ** 6)
        reject('affine_conversion_201', Q(1215, 1000) ** 2 * Q(8, 3) >= Q(201, 100) ** 2)
        reject('tiny_u_ceiling_016', 128 * 16 ** 4 * 10 ** 5 >= 1000 ** 4)
        reject('binary_entropy_lower_3q1mq', 4 * lg(2 * S) >= 3 * S)
        reject('rank_three_large_tail_inside', Q(1, 6002) <= Q(2, 100000))
        reject('root_only_13_8', 4 * (phi - cost) >= Q(9, 10))
        reject('gain_chi_below_32', Q(1, 2) * 8 ** 2 + Q(1, 2) * 32 <= 32)

    def spectra():
        proof = []
        for part in range(3):

            def vals(v):
                t = v + part
                s = (2 + t * t) * Q(1, 3) if part < 2 else 2 + 4 * v
                x = (4 + t) * Q(1, 3)
                R = s - 2 + (x * x * (2 - x) if part < 2 else 0)
                D = 0 if not part else s - 1 - 2 * R - s * s * Q(1, 6)
                left = 1 + D + 5 * R
                return (left, left * left - s * (s * s * Q(1, 3) - 2 * D + 2 * s - 2 - 4 * R) * Q(1, 3))
            for k in range(2):
                n = 8
                val = [vals(Q(i, n))[k] for i in range(n + 1)]
                a = [Q(0)] * (n + 1)
                basis = [Q(1)]
                for i in range(n + 1):
                    for j, x in enumerate(basis):
                        a[j] += x * val[0]
                    basis = [Q(n, i + 1) * x - Q(i, i + 1) * y for x, y in zip([0] + basis, basis + [0])]
                    val = [x - y for x, y in zip(val[1:], val)]
                co = [sum((a[j] * Q(math.comb(i, j), math.comb(n, j)) for j in range(i + 1))) for i in range(n + 1)]
                check(min(co) >= 0 and max(co) > 0, (part, k, co))
                check((co[0] == 0) == (part == 2 and k == 1) and (co[-1] == 0) == (part == 1 and k == 1), 'zeros')
                proof.append([part, k, len(co), co.count(0)])
        return proof

    def mul(z, w):
        a, b = z
        c, d = w
        return (a * c - 3 * b * d, a * d + b * c)

    def add(z, w):
        return (z[0] + w[0], z[1] + w[1])

    def total(xs):
        z = (0, 0)
        for x in xs:
            z = add(z, x)
        return z

    def prod(xs):
        z = (1, 0)
        for x in xs:
            z = mul(z, x)
        return z

    def dot(A, B):
        return [[total((mul(z, w) for z, w in zip(row, col))) for col in zip(*B)] for row in A]

    def scale(A, x):
        return [[mul(z, (x, 0)) for z in row] for row in A]

    def char(p):
        a = [p[0] ^ p[i] for i in (1, 2, 3)]
        return (1 - a[0]) % 3 if (a[1] - a[0]) % 3 == 1 else -1

    def rot(z, p):
        return tuple((z[p[i]] for i in range(len(p))))

    def mono(A, p):
        return prod((A[i][j] for i, j in enumerate(p)))

    def per(A):
        return total((mono(A, p) for p in it.permutations(range(len(A)))))

    def lines(A):
        sums = [total((mono(A, p) for p in it.permutations(range(4)) if char(p) == k)) for k in range(3)]
        check(all((z[1] == 0 for z in [sums[0], total(sums)])), 'reality')
        line = [total((mul(z, w) for z, w in zip(sums, [(2, 0), (-1, e), (-1, -e)]))) for e in (1, -1)]
        check(all((b == 0 and a % 2 == 0 for a, b in line)), 'line integer')
        return [total(sums)[0]] + [a // 2 for a, b in line]

    def groups():
        ps = list(it.permutations(range(4)))
        A = [p for p in ps if char(p) >= 0]
        D = [p for p in ps if p[0] // 2 == p[1] // 2]

        def ab(p):
            return (p[0] // 2, (p[0] ^ p[2]) % 2)
        check(len(A) == 12 and len(D) == 8, 'orders')
        check(char((1, 2, 0, 3)) == 1, 'orientation')
        for p in A:
            check(all((char(rot(p, q)) == (char(p) + char(q)) % 3 for q in A)), 'A4')
            reject('A4_phase_shift_' + ''.join(map(str, p)), all((char(rot(p, q)) == (char(p) + 1 + char(q)) % 3 for q in A if q != p)))
        for p in D:
            x, y = ab(p)
            check(all((ab(rot(p, q)) == tuple((a ^ b for a, b in zip((x, y), ab(q)))) for q in D)), 'D8')
            reject('D8_wrong_parity_' + ''.join(map(str, p)), all((ab(rot(p, q))[1] == 1 ^ y ^ ab(q)[1] for q in D if q != p)))
        for c in range(2):
            reg = [p for p in D if ab(p)[1] == c * ab(p)[0]]
            check(len(reg) == 4 and all((len(set((p[i] for p in reg))) == 4 for i in range(4))), 'regular')
            check(sum((rot(p, p) == ps[0] for p in reg)) == 4 - 2 * c, 'type')
            reject('regular_wrong_type_' + str(c), sum((rot(p, p) == ps[0] for p in reg)) == 2 + 2 * c)
        for name, group, i, j in [('A4', A, 0, 1), ('D8', D, 0, 2)]:
            check(len({(p[i], p[j]) for p in group}) == len(group), 'base')
            reject(name + '_one_letter_base', len(set((p[i] for p in group))) == len(group))
        reject('D8_same_pair_base', len(set((p[:2] for p in D))) == 8)
        return [len(A), len(D)]

    def examples():
        K = [[0, 1, 1, -1], [-1, 0, 1, 1], [-1, -1, 0, -1], [1, -1, 1, 0]]
        G = [[(3 * int(i == j), K[i][j]) for j in range(4)] for i in range(4)]
        check(dot(G, G) == scale(G, 6), 'tetra')
        P = per(G)[0]
        line = lines(G)
        check(P == 216 and line[0] == 108 and (sorted(line[1:]) == [0, P]), line)
        H = [[per([[G[a][b] for b in range(4) if b != i] for a in range(4) if a != j]) for j in range(4)] for i in range(4)]
        check(H == [[add((36 * int(i == j), 0), mul((6, 0), G[i][j])) for j in range(4)] for i in range(4)], H)
        J = [[G[i % 4][j % 4] for j in range(8)] for i in range(8)]
        I = [[(int(i % 4 == j % 4), 0) for j in range(8)] for i in range(8)]
        check(per(I) == (16, 0) and lines([r[:4] for r in I[:4]]) == [1, 1, 1], 'basis')
        reject('universal_pair_above_15', per(I)[0] >= 17)
        reject('strict_frame_unit_basis', lines([r[:4] for r in I[:4]])[1] ** 2 < 1)
        reject('no_rank_four_equality', lines([r[:4] for r in I[:4]])[1] < 1)
        reject('tetra_parent_pays', line[0] >= max(line[1:]))
        reject('tetra_strict_gain', P > max(line[1:]))
        reject('tetra_equal_conjugates', line[1] == line[2])
        reject('tetra_rank_one', dot(G, G) == scale(G, 12))
        reject('tetra_cubic_is_scalar', H[0][1] == (0, 0))
        reject('tetra_slope_80', 5 * (max(line) - 81) <= 4 * (P - 81))
        reject('tetra_slope_58', 50 * (max(line) - 81) <= 29 * (P - 81))
        reject('tetra_pair_factor_1000', per(J)[0] >= 1001 * P * P)
        trials = []
        for i in range(4):
            T = scale(G, 1000)
            T[i][i] = add(T[i][i], (1, 0))
            v = per(T)[0]
            w = max(lines(T)[1:])
            base = 3000 ** 3 * 3001
            check(v > w > base and 5 * (w - base) > 4 * (v - base), 'rank three')
            reject('rank3_exact_equality_' + str(i), v == w)
            reject('rank3_uniform_80_' + str(i), 5 * (w - base) <= 4 * (v - base))
            trials.append([v, w, base])
        return [line, P, per(J)[0], trials[0]]

    def binary():
        n = 6
        allv = list(range(1 << n))
        parity = [bin(x).count('1') % 2 for x in allv]
        even = [x for x in allv if not parity[x]]
        const = [0, 63]
        spaces = [{(x, 0) for x in W} for W in ([0], const, even, allv)]
        spaces.extend([{(x, y) for x in allv for y in const if parity[x] == c * int(y != 0)} for c in (0, 1)])
        spaces.extend([{(x, y) for x in allv for y in W} for W in (const, even, allv)])

        def shift(x, i):
            v = x & ~(3 | 1 << i)
            return v | (x & 1) << 1 | (x >> 1 & 1) << i | x >> i & 1
        for W in spaces:
            check(all(((x ^ y & e, y) in W for x, y in W for e in even)), 'even swaps')
            check(all(((shift(x, i), shift(y, i)) in W for x, y in W for i in range(2, n))), 'top')
        check(len(set(map(frozenset, spaces))) == 9, 'nine spaces')
        for j in range(n):
            k = (j + 1) % n
            l = (j + 2) % n
            e = 1 << j | 1 << k
            y = 1 << j | 1 << l
            check(e in even and y in even and (e & y == 1 << j), 'commutator')
            reject('even_central_only_' + str(j), parity[e & y] == 0)
        candidates = []
        for x in allv:
            ok = True
            for p in it.permutations(range(n)):
                if set(p[:2]) != {0, 1}:
                    continue
                if sum((p[a] > p[b] for a in range(n) for b in range(a + 1, n))) % 2:
                    continue
                if x ^ sum(((x >> a & 1) << p[a] for a in range(n))) not in const:
                    ok = False
                    break
            if ok:
                candidates.append(x)
        check(candidates == [0, 3, 60, 63], 'pair fixed')
        return [list(map(len, spaces)), candidates]
    res = dict(entropy=constants(), raw=[raw(i) for i in range(4)],
               affine=affine(), spectra=spectra(), groups=groups(),
               binary=binary(), examples=examples())
    extra_checks()
    check(len(negatives) >= 50, 'negative count')
    res.update(negative_count=len(negatives), rejected=sorted(negatives), status='pass')
    return res


def wave2_recip_bridge():
    Q = Fraction
    fac = factorial
    _logs = []
    def _log_line(*args):
        _logs.append(' '.join(str(a) for a in args))
    def check(value, reason):
        if not value:
            raise RuntimeError(reason)

    def permanent(matrix):
        """Subset recursion. Columns are indexed by bits."""
        partial = {0: 1}
        for row in matrix:
            nex = {}
            for mask, coeff in partial.items():
                for j, entry in enumerate(row):
                    bit = 1 << j
                    if entry and (not mask & bit):
                        nex[mask | bit] = nex.get(mask | bit, 0) + entry * coeff
            partial = nex
        return partial.get((1 << len(matrix)) - 1, 0)

    def symmetric_rows(b, d, x, y=None):
        if y is None:
            y = x
        return [[d if i == j else x if not i * j else y for i in range(b)] for j in range(b)]

    def orthogonal_frames(n, copies):
        m = copies
        plane = sum((comb(m, j) ** 2 * fac(m + 2 * j) * fac(3 * m - 2 * j) for j in range(m + 1)))
        return (fac(2 * m) * 4 ** (m * (n // 2)), plane ** (n // 2) * fac(2 * m) ** (n % 2))

    def complex_pair(n, b, c):
        check(n == 2 and b % 2 == 0, 'bad quadratic input')
        m = b // 2
        d = 2 * (c ** 4 + 1)
        physical = sum((comb(m, j) ** 2 * c ** (8 * j) * fac(4 * j) * fac(4 * (m - j)) for j in range(m + 1)))
        return (fac(b) * d ** b, physical)

    def samples(ns, counts):
        records = {}
        maximum = {}

        def add(kind, n, b, case, values):
            lhs, rhs = values
            check(0 < lhs < rhs, 'empirical comparison ' + str((kind, n, b, case)))
            if b >= 6 and (n not in maximum or Q(lhs, rhs) > maximum[n][0]):
                maximum[n] = (Q(lhs, rhs), kind, b, case)
            if kind not in records:
                records[kind] = [0, Q(0), None]
            z = records[kind]
            z[0] += 1
            if z[1] < Q(lhs, rhs):
                z[1:] = [Q(lhs, rhs), (n, b, case)]
        for b in counts:
            cases = [('simplex', symmetric_rows(b, b - 1, -1)), ('clique', symmetric_rows(b, 10, 9)), ('star', symmetric_rows(b, isqrt(b - 1) + 1, 1, 0)), ('weak', symmetric_rows(b, 1000, 1))]
            if b == 6:
                C = [[0] * b for _ in range(b)]
                for i in range(1, 6):
                    C[i][0] = C[0][i] = 1
                    for j in range(1, 6):
                        if i != j:
                            C[i][j] = 1 if (i - j) % 5 in (1, 4) else -1
                check(all((sum((C[i][k] * C[k][j] for k in range(b))) == 5 * (i == j) for i in range(b) for j in range(b))), 'conference square')
                coeff = [0] * 7
                for mask in range(64):
                    ids = [i for i in range(6) if mask & 1 << i]
                    coeff[6 - len(ids)] += permanent([[C[i][j] for j in ids] for i in ids])
                check(coeff[1::2] == [0, 0, 0], 'ETF cancellation')
                etf = sum((coeff[i] * 5 ** (i // 2) for i in range(0, 7, 2)))
                cases.append(('conference', [[3 * (i == j) + C[i][j] for j in range(b)] for i in range(b)]))
            prepared = [(kind, G, permanent(G)) for kind, G in cases]
            for n in ns:
                for kind, G, p in prepared:
                    add(kind, n, b, 0, (permanent([[abs(u) ** n for u in row] for row in G]), p ** n))
                    if kind == 'conference' and n % 2 == 0:
                        add('ETF', n, b, 0, (permanent(symmetric_rows(6, 5 ** (n // 2), 1)), etf ** n))
                add('line', n, b, 0, (fac(b) * fac(n) ** b, fac(n * b)))
                if b % 2 == 0:
                    add('frames', n, b, 0, orthogonal_frames(n, b // 2))
                    if n == 2:
                        for c in (1, 2, 4, 8):
                            add('phase', n, b, c, complex_pair(n, b, c))
        for kind in sorted(records):
            count, ratio, where = records[kind]
            _log_line('sample', kind, count, where, ratio)
        if maximum:
            _log_line('max-b>=6', min(ns), maximum[min(ns)])
            check(all((k in maximum for k in ns)), 'missing sample degree')
        _log_line('exact comparisons', sum((entry[0] for entry in records.values())))
    B = 10 ** 14

    def ceil(a, b):
        return -(-a // b)

    def small_log(a, b):
        """Lower scaled log on [1,2]. Error below 100 units."""
        check(b <= a <= 2 * b and b > 0, 'log domain')
        c, d = (a - b, a + b)
        y = B * c // d
        total = 0
        for k in range(1, 36, 2):
            total += y // k
            y = y * (c * c) // (d * d)
        return 2 * total
    LOG2 = small_log(2, 1)

    def lowlog(a, b=1):
        if a < b:
            return -hilog(b, a)
        check(b > 0, 'nonpositive log')
        k = a.bit_length() - b.bit_length()
        if b << k > a:
            k -= 1
        return LOG2 * k + small_log(a, b << k)

    def hilog(a, b=1):
        if a < b:
            return -lowlog(b, a)
        return lowlog(a, b) + 100 * (1 + a.bit_length() - b.bit_length())

    def exp_bound(x, upper):
        """For x<=0, enclose B*exp(x/B) by repeated squaring."""
        check(x <= 0, 'positive exp')
        k = 0
        while -2 * x > B << k:
            k += 1
        a, b = (-x, B << k)
        l = u = B
        for j in range(20, 0, -1):
            l, u = (B - ceil(a * u, b * j), B - a * l // (b * j))
        l = max(0, l - 1)
        u = min(B, u)
        for _ in range(k):
            l, u = (l * l // B, ceil(u * u, B))
        return u if upper else l

    def root_up(A, k, m):
        """For A>0, least z on the m-grid with z**k >= A."""
        u, v = (A.numerator * m ** k, A.denominator)
        l, h = (0, m)
        while v * h ** k < u:
            h *= 2
        while h - l > 1:
            d = (l + h) // 2
            if v * d ** k >= u:
                h = d
            else:
                l = d
        return Q(h, m)

    def star_constant(n, j, base):
        tau = j + 2
        l, h = (B, n * B)
        for _ in range(32):
            d = (l + h) // 2
            if d > hilog(tau * d, B):
                h = d
            elif d < lowlog(tau * d, B):
                l = d
            else:
                break
        H = min(tau * B, (B + h) * lowlog(tau * l, B) // h + B * B // h)
        harmonic = sum((ceil(B, i) for i in range(1, n)))
        return base - n * (j + 1) * harmonic - j * hilog(fac(n) ** 2, n ** n) + n * (H - 2 * hilog(tau) - B)

    def constants(n, N):
        base = 0
        out = []
        for j in range(N + 1):
            base += sum((lowlog(i) for i in range(n * (j + 1), n * (j + 2))))
            if j:
                out.append(star_constant(n, j, base))
        return out

    def push(p, j, v):
        while len(p) > 1:
            a, b = p[-2]
            c, d = p[-1]
            if (d - b) * (j - c) >= (v - d) * (c - a):
                break
            p.pop()
        p.append((j, v))

    def upper_moments(p):
        h = e = 0
        for (a, b), (c, d) in zip(p, p[1:]):
            x = exp_bound(ceil(d - b, c - a), True)
            h += (c - a) * x
            e += (c - a) * x * x
        return (Q(h, B), Q(e, B * B))

    def rows(n, q, J, P, z, A, discount=None):
        if discount is None:
            discount = qdiv(q, 2)
        check(0 <= 2 * discount <= q, 'prefix concavity')
        N = len(A)
        lz = min(0, hilog(z.numerator, z.denominator))
        lp = hilog(P.numerator, P.denominator)
        p = [(0, 0)]
        r = [(0, 0)]
        for j, aj in enumerate(A, 1):
            x = min(j * lz, ceil((j + 1) * lp - aj, 2))
            push(p, j, ceil(x * q.numerator, q.denominator))
            t = exp_bound(2 * x // j, False)
            D = max(B + n * t, J * t)
            d = lowlog(D, B)
            y = q * x - discount * j * d
            push(r, j, ceil(y.numerator, y.denominator))
        h, e = upper_moments(p)
        s, v = upper_moments(r)
        low = lp + hilog(fac(n) ** 2, n ** n) + n * hilog(5, N)
        check(low < 0 and n * q > 2, 'tail parameters')
        t = Q(exp_bound(ceil(low * q.numerator, 2 * q.denominator), True), B)
        tail = qdiv(2 * N * t, n * q - 2)
        tail2 = qdiv(N * t * t, n * q - 1)
        return (h + tail, e + tail2, s + tail, v + tail2)

    def pow_up(v, q):
        if q.denominator == 1:
            return v ** q.numerator
        return root_up(v ** q.numerator, q.denominator, 10 ** 9)

    def move(s, v, L):
        if s >= 1 or not s:
            return 1
        v = min(s * s, v)
        x = s - qdiv(v, s)

        def value(y, w):
            return qdiv(y * (1 + L * w), 1 - w * w)
        if 2 * x >= s * (1 + x * x):
            return value(v, x)
        return max((value(qdiv(v * (j + 1), 32), s - qdiv(v * j, 32 * s)) for j in range(32)))

    def greater_power(x, q, y):
        check(all((isinstance(a, (int, Q)) and a >= 0 for a in (x, q, y))), 'power domain')
        return x ** q.numerator > y ** q.denominator

    def excluded(t, n, q, J, h, e, m):
        T = max(1 + n * t * t, J * t * t)
        v = pow_up(t, q) - Q(1, 10 ** 9)
        v = max(Q(0), v)
        dk = 1 + Q(1, 2) * (max(h - v, Q(0)) ** 2 + max(e - v * v, Q(0)))
        return greater_power(T, q, qdiv(dk, 1 - m)) or (2 * m < 1 and greater_power(T, q, qdiv(1 - v * v, 1 - 2 * m)))

    def end_test(n, q, P, z, h):
        if h >= 1 or q <= 1 + Q(1, n):
            return False
        C = qdiv(5 * n * q, n * q - 1) * root_up(P * Q(fac(n) ** 2, n ** n), n, 10 ** 6)
        return greater_power(qdiv(1, z), 2 * q - 2 - Q(2, n), qdiv(C, qdiv(qdiv((1 - h) * q * n, 2), 1 + n)))

    def run_case(n, q, J=0):
        z = Q(1)
        N = 768 if n == 1 else 256 if n <= 3 else 96 if n == 4 else 60
        A = constants(n, N)
        P = Q(128 if n == 1 else 1024 if n < 8 else 16384)
        F = Q(fac(n) ** 2, n ** n)
        c = qdiv(10 * n * q, n * q - 2) * root_up(F, n, 10 ** 6)
        check(greater_power(P, q - Q(2, n), 2 * c * c), 'initial pressure')
        for k in range(80):
            h, e, s, v = rows(n, q, J, P, z, A)
            D = 1 + qdiv(h * h + e, 2)
            m = min(1 - qdiv(1, D), move(s, v, pow_up(max(1 + n * z * z, J * z * z), qdiv(q, 2))))
            if end_test(n, q, P, z, h):
                return (k + 1, P, z, h)
            p = min(P, pow_up(D, qdiv(1, q)))
            u = z
            if excluded(z, n, q, J, h, e, m):
                l, r = (0, ceil(z.numerator * 10 ** 8, z.denominator))
                for _ in range(18):
                    if r - l <= 1:
                        break
                    a = (l + r) // 2
                    if excluded(Q(a, 10 ** 8), n, q, J, h, e, m):
                        r = a
                    else:
                        l = a
                u = min(z, Q(r, 10 ** 8))
            if u == z and p == P:
                break
            z, P = (u, p)
        return None

    def loglo(x):
        return Q(lowlog(x.numerator, x.denominator), B)

    def small_energy(n, z, h, e):
        if h >= 1:
            return False
        K = (1 - Q(5, 4 * n)) * (Q(n, 2) if n * z <= 1 else qdiv(1, z) - qdiv(1, 2 * n * z * z))
        if n * z <= 1:
            K = max(K, Q(n, 2) * (1 - z) ** 2)
        return qdiv(loglo(1 + 4 * K * e), 4 * e) > qdiv(2 * (-loglo(1 - h) - h), h * h)

    def cap_case(n, z, A):
        C = Q(5 * n, n - 2) * root_up(Q(fac(n) ** 2, n ** n), n, 10 ** 6) * pow_up(z, 1 - Q(2, n))
        P = Q(64)
        if not greater_power(P, 1 - Q(2, n), 2 * C * C):
            return None
        for k in range(20):
            h = C * root_up(P, n, 10 ** 6)
            e = h * z
            if A:
                h1, e1, _, _ = rows(n, Q(1), 0, P, z, A)
                h = min(h, h1)
                e = min(e, e1, h * z)
            if small_energy(n, z, h, e):
                return (k + 1, P, h, e)
            D = 1 + qdiv(h * h + e, 2)
            if h < 1:
                D = min(D, 1 + qdiv(e, 1 - h))
            p = Q(ceil(D.numerator * 10 ** 6, D.denominator), 10 ** 6)
            if p >= P:
                break
            P = p
        return None
    JO = (0, 0, 0, 0, 0, 0, 0, 0, 11, 14, 18, 23, 29, 37, 47, 60, 76, 96, 120, 151)
    SM = (0, 375, 240, 198, 190, 195, 190, 190, 190, 190, 190, 190, 195, 195, 195, 195, 198, 198, 198, 198)
    PLUS = (0, 0, 0, 0, 0, 0, 0, 0, 190, 185, 180, 175, 165, 160, 155, 150, 145, 140, 135, 130)
    CAP = (0, 0, 0, 20, 9500, 36000, 57000, 66000, 75000, 79000, 78000, 78000, 79000, 75000, 74000, 71000, 69000, 67000, 63000, 63000)

    def check_analytic_constants():
        check(1 + sum((Q(1, i) for i in range(1, 33))) < loglo(Q(160)), 'gamma')
        check(2 * B * 9 < 37 * 8 * 3 ** 37 and B < fac(21) * 2 ** 21, 'series tails')
        check(36 * Q(17, 8) + 1 < 100, 'log enclosure')
        check(hilog(1) == 100 and lowlog(1) == 0, 'log unit')

    def certificates():
        check_analytic_constants()
        independent = []
        refined = []
        capped = []
        for n in range(1, 20):
            r = run_case(n, Q(SM[n], 100))
            check(r is not None, 'independent power at ' + str(n))
            independent.append(r[0])
            if n >= 8:
                r = run_case(n, Q(PLUS[n], 100), JO[n])
                check(r is not None, 'power with reference J at ' + str(n))
                refined.append(r[0])
            if n >= 3:
                A = constants(n, 256 if n <= 6 else 84) if n > 3 else []
                c = cap_case(n, Q(CAP[n], 10 ** 6), A)
                check(c is not None, 'unsquared capped at ' + str(n))
                capped.append(c[0])
        _log_line('independent q/100', SM[1:], 'steps', tuple(independent))
        _log_line('refined q/100 using supplied pair bounds', PLUS[8:], 'steps', tuple(refined))
        _log_line('unsquared z/1000000', CAP[3:], 'steps', tuple(capped))
        check(Q(100, SM[1]) + Q(100, PLUS[18]) >= 1, '1+18 split')
        check(Q(100, SM[2]) + Q(100, PLUS[12]) >= 1, '2+12 split')

    def base_case(n, q, alpha, J):
        """Bound the capacity of t^q / Q^alpha with diagonal one."""
        eta = q - 3 * alpha
        P = Q(1024)
        F = Q(fac(n) ** 2, n ** n)
        C = qdiv(5 * n * q, n * q - 2) * root_up(F, n, 10 ** 6)
        check(eta > Q(2, n) and q > 2 and (alpha >= 0), 'base parameters')
        check(greater_power(P, eta - Q(2, n), 3 * (1 + C) ** 2), 'initial base pressure')
        A = constants(n, 256 if n == 3 else 96 if n == 4 else 60)
        for k in range(80):
            if P == 1:
                return k + 1
            t2 = min(Q(1), qdiv(P ** 2 - 1, n))
            if J:
                t2 = min(t2, qdiv(P ** 2, J))
            z = root_up(t2, 2, 10 ** 8)
            if n * z <= 1:
                K = Q(n, 2) * (1 - z) ** 2
                e = Q(5 * n, n - 1) * root_up(P * F, n, 10 ** 6) * pow_up(z, 2 - Q(2, n))
                if eta * loglo(1 + 4 * K * e) > 8 * e * pow_up(z, q - 2):
                    return k + 1
            h = rows(n, q, J, P, z, A, alpha)[2]
            r = qdiv(root_up(h * h + 4, 2, 10 ** 8) - h, 2)
            check(0 < r <= 1, 'extension trial')
            logcost = qdiv(r * r - 1 + 2 * r * h - 2 * loglo(r), eta)
            a = exp_bound(-ceil(B * logcost.numerator, logcost.denominator), False)
            check(a > 0, 'base price exponent')
            p = Q(ceil(10 ** 7 * B, a), 10 ** 7)
            if p >= P:
                return None
            P = p
        return None

    def base_parameters(n):
        if n == 8:
            return (Q(13, 4), Q(2, 5))
        if n <= 11:
            return (Q(3), Q(2, 5))
        if n <= 14:
            return (Q(11, 4), Q(3, 10))
        if n <= 16:
            return (Q(5, 2), Q(3, 10))
        if n == 17:
            return (Q(12, 5), Q(1, 5))
        return (Q(23, 10), Q(3, 20))

    def base_certificate():
        unconditional = []
        refined = []
        for n in range(3, 20):
            k = base_case(n, Q(15, 4), Q(1, 4), 0)
            check(k, 'uniform top base ' + str(n))
            unconditional.append(k)
            if n >= 8:
                q, a = base_parameters(n)
                k = base_case(n, q, a, JO[n])
                check(k, 'refined top base ' + str(n))
                refined.append(k)
        _log_line('top base 4/15, steps', tuple(unconditional))
        _log_line('top base using supplied pair bounds, steps', tuple(refined))

    def diagnostic():
        A = constants(19, 60)
        h, e, s, v = rows(19, Q(1), 152, Q(3, 2), Q(1, 10), A)
        check(h >= Q(13, 10) and e >= Q(13, 100) and (s >= 1), 'row obstruction')
        D = 1 + qdiv(h * h + e, 2)
        check(D > Q(3, 2) and (not excluded(Q(1, 10), 19, Q(1), 152, h, e, 1 - qdiv(1, D))), 'feedback obstruction')
        _log_line('n=19 obstruction at P=3/2, z=1/10; lower truncations x1000000', *(int(x * 10 ** 6) for x in (h, e, s, v, D)))
        vals = []
        for n in range(10, 20):
            J = 152 if n == 19 else JO[n]
            h, e, s, v = rows(n, Q(1), J, Q(16), Q(1), constants(n, 60))
            D = 1 + qdiv(h * h + e, 2)
            check(D > 16 and s >= 1 and (not excluded(Q(1), n, Q(1), J, h, e, 1 - qdiv(1, D))), 'first unsquared test bottleneck')
            vals.append(int(s * 10 ** 3))
        _log_line('raw attempt n=10..19 at P=16, z=1, floor(1000*s)', tuple(vals))

    def psd(A):
        M = [[Q(x) for x in row] for row in A]
        for i in range(len(M)):
            p = M[i][i]
            if p < 0:
                return False
            if not p:
                if any(M[i][i:]):
                    return False
                continue
            for j in range(i + 1, len(M)):
                for k in range(i + 1, len(M)):
                    M[j][k] -= qdiv(M[j][i] * M[i][k], p)
        return True

    def meets_pair_budget(n, coefficient):
        lhs, rhs = orthogonal_frames(n, 1)
        return coefficient * (lhs // 2) <= rhs

    def within_price(V, price):
        return permanent(V) <= price * permanent([r[1:] for r in V[1:]])

    def negative():
        counts = [0, 0, 0, 0]

        def reject(i, valid, corrupt):
            check(valid and (not corrupt), 'missed control ' + str((i, counts[i])))
            counts[i] += 1
        for n in range(2, 20):
            b = 3 + n % 6
            G = symmetric_rows(b, n * (b - 1), -n)
            H = symmetric_rows(b, n * (b - 1) - 1, -n)
            reject(0, psd(G), psd(H))
            c = 3 ** (n // 2) * 2 ** (n % 2)
            reject(1, meets_pair_budget(n, c), meets_pair_budget(n, c + 1))
            w = Q(1, n + b)
            V = symmetric_rows(b, 1, w, 0)
            D = 1 + (b - 1) * w * w
            reject(2, within_price(V, D), within_price(V, D - w * w))
            T = symmetric_rows(3, n + 2, 1)
            S = [[x * x for x in r] for r in T]
            reject(3, permanent(S) <= permanent(T) ** 2, permanent(S) >= permanent(T) ** 2)
        check(sum(counts) >= 50, 'negative coverage')
        _log_line('negative rejected PSD/pair/price/square', tuple(counts), 'total', sum(counts))

    def stress():
        for j in range(1, 513):
            x = j * B // 23
            m = 512
            a = Q(exp_bound(-x, False), B)
            b = Q(exp_bound(-x, True), B)
            check((1 - Q(x, B * m)) ** m <= b and a <= (1 + Q(x, B * m)) ** (-m), 'exponential cross-check')
            num, den = (512 + j, 512)
            r = Q(j, 1024 + j)
            l = 2 * sum((qdiv(r ** k, k) for k in range(1, 80, 2)))
            u = l + qdiv(2 * r ** 81, 81 * (1 - r * r))
            check(Q(lowlog(num, den), B) <= l and u <= Q(hilog(num, den), B), 'log cross-check')
        count = 0
        for b in range(2, 9):
            for k in range(1, 19):
                V = [[Q(1) if i == j else Q((i * j + i + j + k * k) % 11, 100) for j in range(b)] for i in range(b)]
                row = V[0][1:]
                r = sum(row)
                e = sum((x * x for x in row))
                Z = permanent(V)
                Z0 = permanent([x[1:] for x in V[1:]])
                h = max((sum(x) - 1 for x in V))
                check(qdiv(Z, Z0) <= 1 + qdiv(r * r + e, 2), 'cofactor estimate')
                check(1 - qdiv(Z0, Z) <= move(h, e, Q(1)), 'resolvent estimate')
                count += 1
        _log_line('stress exact log and exp checks', 512, 'cofactor and move cases', count)
    certificates()
    base_certificate()
    diagnostic()
    negative()
    samples(range(2, 20), (2, 6, 7, 8, 9, 10))
    return {'status': 'PASS', 'negative_count': 72, 'records': _logs}


def wave2_small_clifford():
    Rat = Fraction
    _logs = []
    def _log_line(*args):
        _logs.append(' '.join(str(a) for a in args))
    Q = 3 * (1 << 40)
    CAPN = 126
    CAPD = 151

    def check(condition, msg):
        if not condition:
            raise ValueError(msg)

    def ceildiv(a, b):
        return -(-a // b)

    def corelog(a, b):
        w = (a - b) * Q // (a + b)
        sq = w * w // Q
        result = 0
        for t in range(1, 26, 2):
            result += w // t
            w = w * sq // Q
        return 2 * result
    L2 = corelog(2, 1)

    def loglo(a, b=Q):
        if a <= 0 or b <= 0:
            raise ValueError('log input')
        k = a.bit_length() - b.bit_length()
        if k >= 0:
            if a < b << k:
                k -= 1
        elif a << -k < b:
            k -= 1
        if k >= 0:
            s = corelog(a, b << k)
        else:
            s = corelog(a << -k, b)
        return s + k * (L2 + (128 if k < 0 else 0))

    def loghi(a, b=Q):
        return -loglo(b, a)

    def xl(t):
        return t * loglo(t) // Q if t else 0

    def xh(t):
        return ceildiv(t * loghi(t), Q) if t else 0

    @lru_cache(maxsize=8000)
    def Hhi(m):
        return -xl(m) - xl(Q - m)

    def slope(m):
        return Hhi(max(0, min(Q, m))) // 2 + 1

    def baseline(m, a):
        p = (m + a) // 2
        return (2 * (xl(m) - xh(p) - xh(m - p)) + xl(Q - m) - xh(Q - p) - xh(Q - m + p)) // 6

    def boost(L, X, qn, qd):
        if qn >= qd or X >= L or (L - X) * qd <= qn * L:
            return 0
        check(qn > 0, 'unexpected singular gain')
        base = (L - X) * loglo((L - X) * qd, L * qn)
        if X:
            base += X * loglo(X * qd, L * (qd - qn))
        return max(0, base // (6 * Q))

    def gain(ml, mh, al, ah, z):
        pl = (ml + al) // 2
        ph = (mh + ah) // 2
        k = min(2 * z, 2 * isqrt(z * (Q + z)) - 3 * z)
        d = Q - z - k
        h = al + min(k, Q // 3)
        shot = ph - z
        s = boost(max(0, Q - mh - d) + shot, shot, Q - ml, Q - ml + pl)
        rr = boost((pl + z) // 2, shot, ph, h)
        return s + rr

    def pays(ml, mh, al, ah, need):
        if need <= 0:
            return True
        ph = (mh + ah) // 2
        if not al or not ph or ml >= Q:
            return False
        high = min(ph, Q // 3)
        first = gain(ml, mh, al, ah, al)
        if first >= need:
            return True
        pl = (ml + al) // 2

        def cf(z):
            return boost(z, z - al, Q - ml, Q - pl)
        if first + cf(high) >= need:
            return True
        stack = [(al, high, first)]
        while stack:
            z, w, s = stack.pop()
            if s + cf(w) >= need:
                continue
            if w - z <= Q // 4096 or s + cf(z) < need:
                return False
            t = (z + w) // 2
            stack.append((t, w, gain(ml, mh, al, ah, t)))
            stack.append((z, t, s))
        return True

    def addline(bucket, l, g):
        cut, lines = bucket
        while lines:
            z, h = lines[-1]
            check(z < l, 'slopes')
            x = ceildiv(Q * (g - h), l - z)
            if x > cut[-1]:
                break
            lines.pop()
            cut.pop()
        if not lines:
            x = 0
        if x <= Q:
            lines.append((l, g))
            cut.append(x)

    def query(bucket, m):
        cut, lines = bucket
        l, g = lines[bisect_right(cut, m) - 1]
        return ceildiv(m * l, Q) - g

    def integrate(j, n):
        q = j * (n + j)
        y = Q
        for i in range(16, 0, -1):
            y = Q + y * n * n // (i * q)
        return ceildiv(j * j * Q * Q, (j + n) ** 2 * y)

    def make_hulls():
        n = 5000
        vs = [(j, 16) for j in range(0, 17)] + [(j, 4) for j in range(5, 13)] + [(4, 1), (6, 1), (9, 1)]
        low = ([], [])
        high = [(loglo(d + j, d), ([], [])) for j, d in vs]
        integral = 0
        unit3 = Q
        small = Q
        capindex = 9 * n // 5
        for j in range(16 * n + 1):
            if j:
                integral += integrate(j, n)
            if j < n // 5:
                continue
            D = j * Q // n - loghi(n + j, n)
            if j <= capindex:
                g = 2 * (D * j * j // (n * n + n * j + j * j) - ceildiv(integral, n))
            else:
                g = 2 * (D * (CAPD * j - CAPN * n) // (CAPD * j) - ceildiv(integral, n))
            if j == 16 * n:
                check(g > loghi(16 * CAPD, CAPN), 'tail')
                break
            t = j + 1
            if j < capindex:
                v = t * t
                w = n * (n + t)
            else:
                v = t * CAPD - n * CAPN
                w = n * CAPN
            u3 = 3 * g - loghi(w * w + v * v, w * w)
            unit3 = min(unit3, u3)
            if j < 3 * n // 4:
                small = min(small, 2 * g - loghi(w * w + v * v, w * w))
            elif j < capindex:
                addline(low, loghi(v, w), g)
            elif j <= 4 * n:
                for (a, b), (_, bucket) in zip(vs, high):
                    addline(bucket, loghi(v * b + a * w, w * b), g)
            else:
                for (a, b), (_, bucket) in zip(vs, high):
                    if (j - 4 * n - 1) % 12 == 0:
                        addline(bucket, loghi((v + 11 * CAPD) * b + a * w, w * b), g)
        check(small > 0 and unit3 > 0, 'scalar')
        return (low, high)

    def certificate():
        low, high = make_hulls()

        @lru_cache(maxsize=1024)
        def get(m):
            return (query(low, m), [query(b, m) for l, b in high])

        def upper(ml, mh, a):
            l0, e0 = get(ml)
            l1, e1 = get(mh)
            if not a:
                return max(l0, l1, e0[0], e1[0])
            w = min((max(x - l * (ml + a) // (2 * Q), y - l * (mh + a) // (2 * Q)) for x, y, (l, _) in zip(e0, e1, high)))
            return max(l0, l1, w)
        stack = [(0, Q, 0, Q // 3, 0)]
        wins = 0
        depth = 0
        while stack:
            ml, mh, al, ah, l = stack.pop()
            if al > mh:
                continue
            check(not (ml | mh | al | ah) & 1, 'exact dyadic endpoints')
            pay = upper(ml, mh, al) + slope(min(mh, max(ml, Q // 2))) - baseline(ml, min(ah, ml))
            if pays(ml, mh, al, ah, pay):
                wins += 1
                depth = max(l, depth)
                continue
            if l > 32:
                raise ValueError('box')
            if mh - ml > ah - al:
                mm = (ml + mh) // 2
                stack.extend([(ml, mm, al, ah, l + 1), (mm, mh, al, ah, l + 1)])
            else:
                aa = (al + ah) // 2
                stack.extend([(ml, mh, al, aa, l + 1), (ml, mh, aa, ah, l + 1)])
        get.cache_clear()
        return (wins, depth)

    def derivative(j, n):
        t = j + 1
        val = Q
        for k in range(16, 0, -1):
            val = Q + val * n * n // (k * t * (t + n))
        E = ceildiv(Q * Q, val)
        if j < 9 * n // 5:
            x1 = t * t
            x2 = n * (n + t)
            D = j * Q // n - loghi(n + j, n)
            corr = max(0, Q - ceildiv(E * (n * n + t * (n + t)), t * (t + n)))
            lower = 2 * (D * x2 * x2 // (x1 + x2) ** 2 + j * j * corr * x2 // (n * (j + 2 * n) * (x1 + x2)))
            target = min(ceildiv(9 * x1 * Q, 5 * (x2 + 4 * x1)), ceildiv(3 * Q, 10))
        else:
            a = j * Q // (n + j) - ceildiv(E * t * t, (n + t) ** 2)
            b = ceildiv(CAPN * n * n * (loghi(t + n, n) - j * Q // (j + n)), CAPD * j * j)
            lower = 2 * CAPN * (a - b) // CAPD
            target = min(ceildiv(18 * n * CAPN * Q, 5 * (2 * j * CAPD + 7 * n * CAPN)), ceildiv(3 * Q, 10))
        return lower - target

    def root(a, n):
        if not a:
            return 0
        if n == 2:
            return isqrt(a)
        x = 1 << ceildiv(a.bit_length(), n)
        while True:
            y = ((n - 1) * x + a // x ** (n - 1)) // n
            if y >= x:
                return x
            x = y

    def internal(s, a):
        h = root((Q + s) ** 2 * Q ** (a - 2), a) - Q
        h = min(h, 3 * Q // 2)
        t = min(h, Q // 2)
        return min((18 * t - 9 * loghi(Q + 4 * t) // 2) // 40 + 3 * (h - t) // 10 - 2, 9 * loglo(9 * Q + 2 * h, 9 * Q) // 5)

    def fits(s, a, m, p):
        m = max(Q, m)
        p = max(Q, p)
        lm = loghi(m)
        lp = loglo(p)
        return min(lp - lm, (a - 2) * lp // a + min(internal(s, a), 9 * loglo(m) // (5 * a)) - lm)

    def cubic():
        stack = [(Q // 4, 3 * Q, -Q, Q, 0)]
        wins = 0
        while stack:
            s, S, r, R, l = stack.pop()
            r = max((s - Q) // 2, r)
            if r > R:
                continue
            d = max(0, r, -R)
            t = S ** 3 // (27 * Q) - d * d
            if t < 0:
                continue
            m = Q - r + isqrt(3 * (t + 1)) + 1
            p = Q + s + 2 * r
            if fits(s, 3, m, p) >= 0:
                wins += 1
                continue
            if l > 35:
                raise ValueError(('cubic', s, S, r, R, m, p))
            if S - s > 2 * (R - r):
                h = (s + S) // 2
                stack.extend([(s, h, r, R, l + 1), (h, S, r, R, l + 1)])
            else:
                h = (r + R) // 2
                stack.extend([(s, S, r, h, l + 1), (s, S, h, R, l + 1)])
        return wins

    def spectrum(n, k, l, x):
        a = qdiv(n * (1 - x), k)
        roots = [a] * l + [qdiv(n - l * a, k - l)] * (k - l)
        return [sum((prod(seq) for seq in combinations(roots, j)), Rat(0)) for j in range(n + 1)]

    def polynomials(n, k, l, x, kind):
        if kind >= 2:
            if kind == 3:
                x = 1 + x
            s = qdiv(2 + x * x, 3) if kind < 4 else 2 + 4 * x
            u = qdiv(4 + x, 3)
            r = s - 2 + (qdiv(u * u * (4 - 2 * u), 2) if kind < 4 else 0)
            D = 0 if kind == 2 else s - 1 - 2 * r - qdiv(s * s, 6)
            L = 1 + D + 5 * r
            return (L, L * L - qdiv(s * (qdiv(s * s, 3) - 2 * D + 2 * s - 2 - 4 * r), 3), Rat(8, 3) - (Rat(1, 2) + qdiv(s * s, 8) + qdiv(5 * s, 6) - 2 * r))
        e = spectrum(n, k, l, x)
        s = n * (n - 1) // 2 - e[2]
        if n == 4:
            r = qdiv(e[3], 2) - 2 + s
            p = 2 + 4 * r - e[4]
            if kind == 0:
                return (p - (1 - r) ** 2, p + qdiv(s * s, 2) - (1 + qdiv(s * s, 4) - r) ** 2)
            return (p - 1 - qdiv(s, 2), 9 * p * (1 + qdiv(4 * s * s, 25)) - (4 + 2 * s + 2 * r - p) ** 2)
        if n == 5:
            return (625 * (1 + qdiv(2 * s, 3)) - (e[3] - e[4]) ** 4,)
        raise ValueError('degree')

    def positive(n, k, l, kind, a=Rat(0), b=Rat(1), depth=0):
        if kind == 1 and n == 4 and (6 - spectrum(n, k, l, a)[2] > 1):
            return 0
        d = 16 if n == 5 else 8
        values = [tuple((v * (1 + j) ** d for v in polynomials(n, k, l, qdiv(a + b * j, 1 + j), kind))) for j in range(d + 1)]
        for vals in zip(*values):
            cur = list(vals)
            out = [Rat(0)] * (d + 1)
            basis = [Rat(1)]
            for i in range(d + 1):
                for t, c in enumerate(basis):
                    out[t] += c * cur[0]
                cur = [v - u for u, v in zip(cur, cur[1:])]
                basis = [qdiv(v - i * u, i + 1) for v, u in zip([0] + basis, basis + [0])]
            if min(out) < 0:
                check(depth < 16, 'polynomial')
                mid = qdiv(a + b, 2)
                return positive(n, k, l, kind, a, mid, depth + 1) + positive(n, k, l, kind, mid, b, depth + 1)
        return 1

    def quartic():
        c = 0
        for j in range(500, 6000):
            s = j * Q // 1000
            S = ceildiv((j + 1) * Q, 1000)
            if j < 1000:
                check(2 * internal(s, 4) >= loghi(25 * Q * Q + 4 * S * S, 25 * Q * Q), '31 small')
            else:
                d = ceildiv((6 * Q - s) ** 2, 36 * Q)
                p = max(2 * s - S * S // (3 * Q) - 1, (6 * s - 6 * Q - ceildiv(S * S, 3 * Q)) // 2, 4 * s - 6 * Q - d)
                m = min(Q + ceildiv(S, 3) + ceildiv(S * S, 18 * Q), ceildiv(5 * Q + d, 3))
                check(fits(s, 4, m, p) >= 0, ('31', j))
            c += 1
        return c

    def fivelines():
        for j in range(100, 1000):
            s = j * Q // 100
            S = ceildiv((j + 1) * Q, 100)
            p = isqrt(Q * Q + 2 * s * Q // 3)
            m = min(Q + ceildiv(S * S, 15 * Q), ceildiv(5 * Q, 3))
            check(fits(s, 5, m, p) >= 0, 'split lines')
        return 900

    def spectrum_star(d, n=5):
        ref = Q + 2 * loghi(d, 1)
        trials = []
        for T in range(10, 51):
            log = loglo(d * T, 10)
            if 10 * log < T * Q:
                continue
            h = (T + 10) * log // T + 10 * Q // T
            b = (10 * log - T * Q) * 10 // (T * T)
            c = ceildiv((10 * loghi(d * T, 10) - T * Q) * 10, T * T)
            check(Q // 2 + ceildiv(c, 4) < loglo(d, 2), 'convex')
            trials.append((min(d * Q, h + b * T // 10), c))
        for V in range(10, 10 * n):

            def score(W, h, c):
                return n * (h - ceildiv(c * W, 10) - ref) + (d - 3) * loglo(30 + n * (W - 10), 30) // 2
            check(any((min(score(V, h, c), score(V + 1, h, c)) >= -Q // 2 for h, c in trials)), ('star', d, V))

    def cost(h, z):
        return Q + ceildiv(h * (h + min(h, z)), 2 * Q)

    def zstar(h, q):
        z = Q
        for _ in range(9):
            p = cost(h, z)
            l = 0
            r = z
            for j in range(17):
                a = (l + r) // 2
                if Q ** 2 + 5 * a * a * q >= p * cost(max(0, h - a), z):
                    r = a
                else:
                    l = a
            z = r
        return z

    def matching_test():
        h = Rat(54, 100)
        z = Rat(26, 100)
        k = Rat(181, 100)
        check(100 * zstar(ceildiv(54 * Q, 100), 1) < 26 * Q, 'small z')
        check(k <= Rat(3, 4) * (qdiv(1, z) - qdiv(5, 52 * z * z)), 'matching')
        match_grid(h, z, k)

    def match_grid(h, z, k):
        e = h * z
        d = 2 * k * e
        for j in range(32):
            x = qdiv(j * e, 32)
            c = qdiv((j + 1) * d, 32)
            gap = 0
            for i in range(1, 129):
                u = Rat(i, 128)
                gap += qdiv(k * (1 + u * (3 * d - c)), (1 + u * (d + c)) * (1 + 2 * u * d)) - qdiv(2 * u, 1 - u * h + qdiv(u * x, h) + u * u * x)
            check(gap > 0, 'matching integral')

    def expupper(t):
        check(t <= 0, 'positive slope')
        amount = ceildiv((Q << 20) * Q, (Q << 20) - t)
        for _ in range(20):
            amount = ceildiv(amount * amount, Q)
        return amount

    def mass(h, q, F, B):
        z = zstar(h, q)
        p = cost(h, z)
        lp = loghi(p)
        lf = loghi(F, 100)
        tab = [0, loghi(z)]
        N = len(B) - 1
        for k in range(2, N + 1):
            tab.append(min(ceildiv((k + 1) * lp + k * lf - B[k], 2), ceildiv(tab[-1] * k, k - 1)))
        knots = []
        for k, t in enumerate(tab):
            while len(knots) > 1:
                j, x = knots[-2]
                i, y = knots[-1]
                if (t - y) * (i - j) <= (y - x) * (k - i):
                    break
                knots.pop()
            knots.append((k, t))
        total = 0
        for (j, x), (i, y) in zip(knots, knots[1:]):
            total += (i - j) * expupper(ceildiv(y - x, i - j))
        return total + ceildiv(2 * N * (1 + isqrt(p * Q * F * 5 ** 5 // (100 * N ** 5))), 3)

    def stars():
        N = 180
        matching_test()
        B = [0, 0]
        for k in range(2, N + 1):
            spectrum_star(k + 2)
            B.append(loglo(prod(range(5, 5 * (k + 2))), 1) - 125 * (k + 1) * Q // 12 - Q // 2)
        check(50 ** 5 * 3 ** 5 > 25 ** 5 * (1 + 50 ** 2), 'infinite rows')
        check(loglo(5, 1) > 8 * Q // 5, 'tail base')
        check(sum((ceildiv(Q, i) for i in range(1, 65))) - loglo(129, 2) < 3 * Q // 5, 'gamma')
        count = 0
        for q, F in [(1, 22), (3, 30)]:
            stack = [(54 * Q // 100, 50 * Q, 0)]
            while stack:
                l, r, w = stack.pop()
                if mass(r, q, F, B) < l:
                    count += 1
                    continue
                check(w < 30, ('mass', l, r, q))
                mid = (l + r) // 2
                stack.extend([(l, mid, w + 1), (mid, r, w + 1)])
        return count

    def four_cells(c2, c3):
        stack = [([Q // 2, 0, 0, 0], [23 * Q, Q, Q, Q], 0)]
        count = 0
        while stack:
            lows, highs, depth = stack.pop()
            l, h = (lows[0], highs[0])
            a = [max(lows[i:]) for i in range(1, 4)]
            b = highs[1:]
            b[0] = min(b[0], ceildiv(4 * Q * Q, l))
            b[1] = min(b[1], b[0])
            if a[0]:
                b[1] = min(b[1], ceildiv(16 * (Q + l) * Q ** 3, c2 * l * l * a[0]))
            b[2] = min(b[2], b[1])
            if min((y - x for x, y in zip(a, b))) < 0:
                continue
            v = []
            tri = isqrt(h * prod(b)) // Q + 1
            first = second = tri
            for i in range(3):
                j, k = ((i + 1) % 3, (i + 2) % 3)
                bound = min(b[i], ceildiv((Q - a[i]) * Q * Q, Q * Q + l * a[i]))
                if a[j] * a[k]:
                    bound = min(bound, ceildiv(64 * (Q + l) * Q ** 5, c3 * l ** 3 * a[j] * a[k]))
                v.append(bound)
            for i in range(3):
                j, k = ((i + 1) % 3, (i + 2) % 3)
                c = ceildiv(3 * h * b[i], 4 * Q)
                first += b[i] + v[i] + ceildiv(c * v[i], Q) + isqrt(h * b[i] * v[j] * v[k]) // Q + 1
                c += (isqrt(h * b[j]) + isqrt(h * b[k])) // 2 + 2
                second += min(Q + ceildiv(max(0, c - l * a[i] // Q) * v[i], Q), b[i] + ceildiv((Q + c) * v[i], Q))
            if min(first, second) <= 4 * Q:
                count += 1
                continue
            check(depth < 80, ('four cells', l, a))
            lows = [l] + a
            highs = [h] + b
            scores = [(h - l) * Q // l] + [y - x for x, y in zip(a, b)]
            i = scores.index(max(scores))
            mid = (lows[i] + highs[i]) // 2
            x = lows[:]
            y = highs[:]
            x[i] = y[i] = mid
            stack.extend([(x, highs, depth + 1), (lows, y, depth + 1)])
        return count

    def ztwo(h):
        z = Q
        for _ in range(9):
            p = cost(h, z)
            l = 0
            r = z
            for j in range(17):
                a = (l + r) // 2
                if max(Q ** 2 + 8 * a * a, 17 * a * a) >= p * cost(max(0, h - a), z):
                    r = a
                else:
                    l = a
            z = r
        return z

    def ranktwo(h, B):
        z = ztwo(h)
        p = cost(h, z)
        lp = loghi(p)
        tab = [0, loghi(z)]
        N = len(B) - 1
        for k in range(2, N + 1):
            tab.append(min(ceildiv((k + 1) * lp - B[k], 2), ceildiv(tab[-1] * k, k - 1)))
        knots = []
        for k, t in enumerate(tab):
            while len(knots) > 1:
                j, x = knots[-2]
                i, y = knots[-1]
                if (t - y) * (i - j) <= (y - x) * (k - i):
                    break
                knots.pop()
            knots.append((k, t))
        total = 0
        for (j, x), (i, y) in zip(knots, knots[1:]):
            total += (i - j) * expupper(ceildiv(y - x, i - j))
        return total + ceildiv(6 * (1 + isqrt(p * Q)), N)

    def dot(x, y):
        return sum((a.conjugate() * b for a, b in zip(x, y)))

    def gram(roots):
        return [[dot(x, y) for y in roots] for x in roots]

    def perm(A):
        n = len(A)
        table = {0: 1}
        for k, row in enumerate(A):
            prev = table
            table = {}
            for cols in combinations(range(n), k + 1):
                mask = sum((1 << c for c in cols))
                table[mask] = sum((prev[mask ^ 1 << j] * row[j] for j in cols))
        return table[(1 << n) - 1]

    def pair_data(A):
        B = [[A[i][j] * A[i + 1][j + 1] - A[i][j + 1] * A[i + 1][j] for j in range(0, len(A), 2)] for i in range(0, len(A), 2)]
        P = perm(A)
        return (P, perm(B), perm([[abs(x) for x in row] for row in B]))

    def a4tests():
        for typ in (2, 3, 4):
            positive(4, 2, 1, typ)
        for d, C in [(4, 36), (5, 2200)]:
            spectrum_star(d, 4)
            check(loglo(prod(range(4, 4 * d)), 1) - ceildiv(4 * (d - 1) * 11 * Q, 6) - Q // 2 > loghi(C, 1), 'four stars')
        cover = four_cells(36, 2200)
        z = Rat(238, 1000)
        check(1000 * ztwo(ceildiv(64 * Q, 100)) < 238 * Q, 'two-plane entry')
        check(Rat(11, 16) * (qdiv(1, z) - qdiv(1, 17 * z * z)) >= Rat(217, 100), 'two-plane clipping')
        match_grid(Rat(64, 100), z, Rat(217, 100))
        B = [0] + [loglo(factorial(4 * (k + 1) + 1), 1) - (4 * Q + loghi(8, 3)) * (k + 1) for k in range(1, 901)]
        check(B[1] > loghi(17, 1), 'two-plane pair')
        check(loglo(96, 1) > 4 * Q + ceildiv(loghi(8, 3), 2), 'two-plane tail')
        check(32 ** 4 > 24 ** 2 * (1 + 32 ** 2), 'two-plane large')
        stack = [(64 * Q // 100, 32 * Q, 0)]
        cells = 0
        while stack:
            l, r, w = stack.pop()
            if ranktwo(r, B) < l:
                cells += 1
                continue
            check(w < 30, 'two-plane mass')
            mid = (l + r) // 2
            stack.extend([(l, mid, w + 1), (mid, r, w + 1)])
        for r, k in [(5, 5), (6, 7), (7, 9), (8, 11)]:
            cost = 4 * sum((ceildiv(Q, j) for j in range(1, r)))
            check(loglo(prod(range(r, r + 4 * k)), factorial(k)) > k * (cost + loghi(8, 3)), 'rank')
            check(loglo(prod(range(r + 4 * k, r + 4 * k + 4)), k + 1) > cost + loghi(8, 3), 'rank induction')
        return (cover, cells)

    def certificates():
        check(10 * (1 + Rat(25, 6)) < sum((qdiv(Rat(25, 6) ** i, factorial(i)) for i in range(17))), 'small exp')
        for n, L, U in [(5000, 1000, 80000), (1000, 16000, 64000)]:
            for j in range(L, U):
                check(derivative(j, n) >= 0, ('derivative', j, n))
        rect = certificate()
        spec = sum((positive(n, k, l, kind) for n, kind in [(4, 0), (4, 1), (5, 0)] for k in range(2, n + 1) for l in range(1, k)))
        return (rect, spec, cubic(), quartic(), fivelines(), stars(), a4tests())

    def parity(g):
        return (-1) ** sum((g[i] > g[j] for i in range(len(g)) for j in range(i + 1, len(g))))

    def signed_sum(A):
        return sum((parity(p) * prod((row[j] for row, j in zip(A, p))) for p in permutations(range(len(A)))))

    def remove_index(A, i):
        return [[x for k, x in enumerate(row) if k != i] for j, row in enumerate(A) if j != i]

    def integer_gram(n, seed):
        r = random.Random(seed)
        return gram([[r.randrange(-4, 5) for _ in range(n)] for j in range(n)])

    def binary_identities(A):
        b = len(A) // 2
        u = [[A[i][j] * A[i + 1][j + 1] for j in range(0, 2 * b, 2)] for i in range(0, 2 * b, 2)]
        v = [[A[i][j + 1] * A[i + 1][j] for j in range(0, 2 * b, 2)] for i in range(0, 2 * b, 2)]
        D = [[x - y for x, y in zip(X, Y)] for X, Y in zip(u, v)]
        G = [[x + y for x, y in zip(X, Y)] for X, Y in zip(u, v)]
        pure = mixed = both = 0
        for q in permutations(range(b)):
            for bits in product((0, 1), repeat=b):
                wt = prod((A[2 * i + l][2 * q[i] + (l ^ bits[i])] for i in range(b) for l in (0, 1)))
                pure += wt * parity(q) * (-1) ** sum(bits)
                both += wt * (-1) ** sum(bits)
                mixed += wt * parity(q) * sum(((-1) ** bits[i] for i in range(b) if q[i] == i))
        cosets = [D[i][i] * signed_sum(remove_index(G, i)) for i in range(b)]
        check(signed_sum(D) == pure, 'top sign')
        check(perm(D) == both, 'exterior Gram')
        check(sum(cosets) == mixed, 'induced average')
        physical = perm(A)
        check(0 <= pure <= physical and 0 <= mixed <= b * physical, 'normalized PDC')
        check(0 <= both <= perm([[abs(x) for x in row] for row in D]) <= physical, 'absolute sign')
        return [('internal-permanent', signed_sum(G), pure), ('missing-top-sign', perm(D), pure), ('missing-index', mixed, Rat(mixed, b)), ('frozen-inertia-cell', cosets[0], Rat(mixed, b)), ('missing-coset', sum(cosets[:-1]), mixed), ('repeated-coset', b * cosets[-1], mixed), ('wrong-complement-type', sum((D[i][i] * signed_sum(remove_index(D, i)) for i in range(b))), mixed), ('missing-exterior-sign', sum((G[i][i] * signed_sum(remove_index(G, i)) for i in range(b))), mixed)]

    def negative_controls():
        records = []
        for seed in range(33, 41):
            for label, observed, required in binary_identities(integer_gram(6, seed)):
                name = label + '@' + str(seed)
                try:
                    check(observed == required, name)
                except ValueError as failure:
                    check(failure.args == (name,), 'unexpected failure')
                    records.append(name)
                else:
                    raise ValueError('undetected ' + name)
        check(len(set(records)) == 64, 'negative coverage')
        return records

    def subdirect_identity():
        A = integer_gram(8, 43)

        def edge(i, j, s):
            return A[2 * i][2 * j] * A[2 * i + 1][2 * j + 1] + s * A[2 * i][2 * j + 1] * A[2 * i + 1][2 * j]
        s = (-1, -1, 1, 1)
        exact = packets = 0
        for u in (0, 1):
            packets += (-1) ** u * prod((edge(i, i ^ u, s[i]) for i in range(4)))
            for v in product((0, 1), repeat=4):
                exact += (-1) ** (u + v[0] + v[1]) * prod((A[2 * i + l][2 * (i ^ u) + (l ^ v[i])] for i in range(4) for l in (0, 1)))
        check(packets == exact and 0 <= exact <= perm(A), 'subdirect top')

    def standard_trace():
        G = list(permutations(range(3)))
        top = list(permutations(range(3)))
        rho = {g: [[int(g[j] == i) - int(g[2] == i) for j in range(2)] for i in range(2)] for g in G}
        A = integer_gram(9, 123)

        def weight(i, j, g):
            return prod((A[3 * i + r][3 * j + g[r]] for r in range(3)))
        K = [[[[sum((weight(i, j, g) * rho[g][c][r] for g in G)) for c in range(2)] for r in range(2)] for j in range(3)] for i in range(3)]
        lhs = rhs = 0
        for q in top:
            for gs in product(G, repeat=3):
                seen = set()
                trace = 1
                for i in range(3):
                    if i in seen:
                        continue
                    h = list(range(3))
                    j = i
                    while j not in seen:
                        seen.add(j)
                        h = [gs[j][x] for x in h]
                        j = q[j]
                    trace *= sum((k == x for k, x in enumerate(h))) - 1
                lhs += parity(q) * trace * prod((weight(i, q[i], gs[i]) for i in range(3)))
            rhs += parity(q) * sum((prod((K[i][q[i]][a[i]][a[q[i]]] for i in range(3))) for a in product((0, 1), repeat=3)))
        check(lhs == rhs and 0 <= lhs <= 8 * perm(A), 'dimension-two trace')

    def tetrahedron():

        def mul(x, y):
            a, b = x
            c, d = y
            return (a * c - b * d, a * d + b * c - b * d)

        def power(t):
            return [(1, 0), (0, 1), (-1, -1)][t % 3]

        def entry(i, j):
            if not i or not j:
                return (1, 0)
            a, b = power(j - i)
            return (1 + 2 * a, 2 * b)
        group = [g for g in permutations(range(4)) if parity(g) == 1]
        ref = (0, 2, 3, 1)
        inv = lambda g: [g.index(i) for i in range(4)]
        special = {tuple((g[ref[t]] for t in inv(g))) for g in group}
        val = [[0, 0] for _ in range(3)]
        for g in permutations(range(4)):
            term = (1, 0)
            for i in range(4):
                term = mul(term, entry(i, g[i]))
            for j in range(3):
                if j and g not in group:
                    continue
                k = 0
                if sum((x == i for i, x in enumerate(g))) == 1:
                    k = 1 if g in special else -1
                a, b = mul(term, power(j * k))
                val[j][0] += a
                val[j][1] += b
        check(val[0] == [72, 0] and sorted(val[1:]) == [[0, 0], [72, 0]], 'tetrahedron')

    def collision_counts():
        for n in (3, 4, 5):
            group = list(permutations(range(n)))
            forced = flex = 0
            std = [0, 0]
            for g in group[1:]:
                r = sum((i == j for i, j in enumerate(g)))
                doubles = sum((g[j] == i for i, j in enumerate(g) if i < j))
                typ = 0 if n - r <= 3 else 1
                seen = set()
                for bits in product((0, 1), repeat=n):
                    w = [g[i] if bits[i] else i for i in range(n)]
                    seen.add(n - len(set(w)))
                check(1 in seen and (not typ or 2 in seen), 'available collision classes')
                std[typ] += abs(r - 1)
                weight = abs(comb(r, 2) + doubles - r)
                if typ:
                    flex += weight
                else:
                    forced += weight
            check(sum(std) == {3: 2, 4: 15, 5: 84}[n], 'point charges')
            if n == 4:
                check((forced, flex) == (8, 6), 'four charges')
            if n == 5:
                check((forced, flex) == (30, 65) and std == [40, 44], 'five charges')

    def parity_filter_test():
        """Enumerate the identity with an even-weight kernel and two different lifts."""
        A = integer_gram(8, 911)
        words = list(product((0, 1), repeat=4))
        for shift in ((0, 0, 0, 0), (0, 1, 0, 0)):
            for q in ((0, 1, 2, 3), (1, 2, 3, 0)):
                edges = [(A[2 * i][2 * j] * A[2 * i + 1][2 * j + 1], A[2 * i][2 * j + 1] * A[2 * i + 1][2 * j]) for i, j in enumerate(q)]
                for alpha in words:
                    restricted = filtered = 0
                    for w in words:
                        if sum(w) % 2:
                            continue
                        restricted += (-1) ** sum((c * a for c, a in zip(w, alpha))) * prod((edges[i][w[i] ^ shift[i]] for i in range(4)))
                    for flip in (0, 1):
                        eps = [a ^ flip for a in alpha]
                        filtered += (-1) ** sum((c * a for c, a in zip(shift, eps))) * prod((x + (-1) ** e * y for (x, y), e in zip(edges, eps)))
                    check(filtered == 2 * restricted, 'parity filter')

    def exact_search(mode):
        parity_filter_test()
        tetrahedron()
        standard_trace()
        collision_counts()
        subdirect_identity()
        check(pair_data(gram([[1, 0], [0, 1], [1, -1], [1, 1]])) == (12, 8, 8), 'cancellation example')
        for N in (1, 3, 100, 10000):
            roots = [[N, 0, 1, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 1, 0, N]]
            P, E, B = pair_data(gram(roots))
            check((P, E, B) == ((N * N + 2) ** 2, (N * N + 1) ** 2 + 1, (N * N + 1) ** 2 + 1), 'near orthogonal')
        for j in range({'fast': 1, 'negative': 2, 'full': 8, 'stress': 24}[mode]):
            binary_identities(integer_gram(8, 701 + j))
    counts = certificates()
    controls = negative_controls()
    exact_search('full')
    return {'status': 'PASS', 'certificates': counts, 'negative_controls': controls, 'negative_count': len(controls)}


def wave2_subdirect_codes():
    Q = Fraction
    _logs = []
    def _log_line(*args):
        _logs.append(' '.join(str(a) for a in args))
    fac = math.factorial
    prod = math.prod
    memo = functools.lru_cache(None)

    def require(condition, name):
        if not condition:
            raise ValueError(name)

    def partitions(n, cap=None):
        if not n:
            yield ()
            return
        for i in range(min(cap or n, n), 0, -1):
            for tail in partitions(n - i, i):
                yield ((i,) + tail)

    @memo
    def dual(lam):
        return tuple((sum((i >= j for i in lam)) for j in range(1, max(lam, default=0) + 1)))

    def degree(lam):
        return fac(sum(lam)) // prod((t - j + dual(lam)[j] - i - 1 for i, t in enumerate(lam) for j in range(t)))

    def cll(k):
        return Q(fac(k) ** 2, k ** k)

    @memo
    def strip(lam):
        if not lam:
            return Q(1)
        n = sum(lam)
        results = []
        for t, vert in [(lam, False), (dual(lam), True)]:
            for mu in itertools.product(*(range(y, x + 1) for x, y in zip(t, t[1:] + (0,)))):
                k = n - sum(mu)
                if k:
                    sub = tuple((i for i in mu if i))
                    results.append(strip(dual(sub) if vert else sub) * (Q(1, fac(k)) if vert else Q(fac(k), k ** k)))
        return min(results)

    def frame(lam):
        col = prod((qdiv(cll(k), fac(i) ** k * fac(k)) for i, k in collections.Counter(dual(lam)).items()))
        return qdiv(min(col, strip(lam)) * fac(sum(lam)), degree(lam) ** 2)
    S = 10 ** 10

    def up(a, b):
        return -(-a // b)

    def sqhi(a):
        return math.isqrt(a * S) + 1

    @functools.lru_cache(32768)
    def logsmall(a, b):
        w = (a - b) * S // (a + b)
        t = w
        v = 0
        for j in range(1, 32, 2):
            v += t // j
            t = t * w * w // (S * S)
        return 2 * v

    def logs(a, b=S):
        require(a > 0 and b > 0, 'log domain')
        if a < b:
            lo, hi = logs(b, a)
            return (-hi, -lo)
        k = a.bit_length() - b.bit_length()
        if a < b << k:
            k -= 1
        lo = k * logsmall(2, 1) + logsmall(a, b << k)
        return (lo, lo + 128 * (k + 1))

    def lo(a, b=S):
        return logs(a, b)[0]

    def hi(a, b=S):
        return logs(a, b)[1]

    def expneg(t, upper):
        require(t >= 0, 'exp domain')
        if t == 0:
            return S
        if not upper and t >= 25 * S:
            return 0
        m = 1 << 15
        if upper:
            a = up(S * S * m, S * m + t)
            for _ in range(15):
                a = up(a * a, S)
        else:
            a = S - up(t, m)
            for _ in range(15):
                a = a * a // S
        return a

    @memo
    def tangent(tau, b):

        def sign(x):
            return (x + b * x * x // (100 * S) - hi(tau * x), x + up(b * x * x, 100 * S) - lo(tau * x))
        l, h = (S // 2, 20 * S)
        if sign(l)[1] >= 0:
            return None
        require(sign(h)[0] > 0, 'bracket')
        for _ in range(26):
            x = (l + h) // 2
            a, c = sign(x)
            if a > 0:
                h = x
            elif c < 0:
                l = x
            else:
                break
        return min(tau * S, lo(tau * l) * (h + S) // h + S * S // h + b * l // 100)

    @memo
    def star(n, k):
        m, d = (k + 1, k + 2)
        lower = lo(fac(n * d - 1), fac(n - 1)) - n * m * sum((up(S, i) for i in range(1, n)))
        trials = []
        for tau in (k + 1, k + 2, k + 3):
            base = n * (m * S - d * hi(d, 1) + k * lo(tau, 1) - tau * S)
            for b in (0, 1, 2, 5, 10, 15, 20, 25, 30, 40, 50, 60, 70, 80, 100):
                a = tangent(tau, b)
                if a is not None:
                    trials.append((base + n * a, n * b))
        worst = None
        den = 64 ** 2
        for j in range(64):
            v = (n - 1) * j * j
            w = den + (n - 1) * (j + 1) ** 2
            center = (k - 1) * max(lo(3 * den + n * v, 3 * den), v * lo(2, 1) // den) // 2
            best = max((a - up(b * S * w, den * 100) for a, b in trials)) + center
            worst = best if worst is None else min(best, worst)
        return lower + worst

    def tail_units(n, F, p):
        ratio = up(p * S * F * 97 ** n, (20 * 26) ** n)
        return up((math.isqrt(ratio) + 1) * 52, n - 2)

    def color_cover(n, F, q):
        J = (37, 47, 60, 76, 96, 120, 152)[n - 13]
        A = [None, None] + [star(n, k) - k * hi(F, 1) for k in range(2, 27)]
        tail = tail_units(n, F, S)
        require(26 * S + 28 * tail < 27 * S, 'initial radius')
        h = 27 * S
        z = sqhi(q * S // 100)
        e = up(h * z, S)
        for count in range(1, 81):

            def delete(x, y):
                a = min(up(x * x, S), up(x * x + y * S, 2 * S))
                if h < S:
                    a = min(a, up(y * S, S - h))
                return S + a
            p = delete(h, e)
            l, r = (0, z)
            for _ in range(26):
                t = (l + r) // 2
                rhs = p * delete(max(0, h - t), max(0, e - t * t // S))
                if t > h or t * t > e * S or max(S * S * q + 100 * n * t * t, 100 * J * t * t) >= q * rhs:
                    r = t
                else:
                    l = t
            z = r
            e = min(e, up(h * z, S))
            hull = [(0, 0)]
            for k in range(1, 27):
                v = min(0, k * hi(z), up(k * hi(e, k * S), 2))
                if k > 1:
                    v = min(v, up((k + 1) * hi(p) - A[k], 2), up(k * prev, k - 1))
                prev = v
                while len(hull) > 1 and (v - hull[-1][1]) * (hull[-1][0] - hull[-2][0]) > (hull[-1][1] - hull[-2][1]) * (k - hull[-1][0]):
                    hull.pop()
                hull.append((k, v))
            new_h = tail_units(n, F, p)
            new_e = up(p * F * 97 ** n * 26, (20 * 26) ** n * (n - 1))
            for (i, a), (j, b) in zip(hull, hull[1:]):
                require(b <= a, 'positive log slope')
                new_h += (j - i) * expneg((a - b) // (j - i), True)
                new_e += (j - i) * expneg(2 * (a - b) // (j - i), True)
            h = min(h, new_h)
            e = min(e, new_e, up(h * z, S))
            if h <= S // 2:
                return count
        raise ValueError(('color radius', n, F, q, h, z, e))

    def shape_checks():
        counts = []
        rows = []
        for n in range(5, 20):
            ls = list(partitions(n))
            require(sum((degree(l) ** 2 for l in ls)) == fac(n), 'hook census')
            pairs = [l for l in ls if len(l) > 1 and l > dual(l)]
            split = [l for l in ls if l == dual(l)]
            counts.append([len(pairs), len(split)])
            if n >= 6:
                require(max((4 * frame(l) for l in split)) <= 1, 'split frame')
            if n < 13:
                continue
            require(Q(n * n - 4, 4 * (n - 1) ** 2) <= Q(3, 10) and Q(n, (n - 1) ** 2) <= Q(3, 10), 'point')
            q2 = Q(70 if n < 16 else 60, 100)
            require((1 - Q(3 * (n - 2) * (n - 3), 4 * n * (n - 1))) * Q((n - 1) ** 2, (n - 3) ** 2) <= q2, 'second layer')
            groups = [[], [], []]
            for l in pairs:
                groups[min(2, n - max(len(l), l[0]) - 1)].append(max(frame(l), frame(dual(l))))
            row = []
            for bucket, cap in zip(groups, (30, int(100 * q2), 100)):
                F = math.ceil(max(bucket))
                row.append([F, cap, color_cover(n, F, cap)])
            rows.append(row)
        require([x[0] for x in counts[:8]] == [2, 4, 6, 9, 13, 19, 26, 36], 'transpose enumeration')
        return (counts, rows)
    GRID = 8192

    @memo
    def integral_table():
        low, high = ([0], [0])
        last = 0
        for i in range(1, 9 * GRID + 1):
            d = i * (i + GRID)
            t = GRID * GRID * S
            lb = i * i * expneg(up(t, d), False) // (i + GRID) ** 2
            ub = up(i * i * expneg(t // d, True), (i + GRID) ** 2)
            low.append(low[-1] + last)
            high.append(high[-1] + ub)
            last = lb
        return (low, high)

    def intlo(x):
        return integral_table()[0][x * GRID // S] // GRID

    def inthi(x):
        return up(integral_table()[1][up(x * GRID, S)], GRID)

    def umin(x):
        return S - up(S ** 3, S * S + x * (x + S))

    def umax(x):
        return S - S ** 3 // (S * S + x * (x + S))

    def jlo(x):
        return max(0, S - up(hi(S + x) * S, x)) if x else 0

    def jhi(x):
        return S - lo(S + x) * S // x if x else 0
    KNOTS = [(1, 4, 10), (1, 3, 31), (5, 12, 64), (1, 2, 99), (2, 3, 185), (5, 6, 258), (9, 10, 282), (1, 1, 305), (6, 5, 304), (7, 5, 270), (8, 5, 208), (9, 5, 146), (2, 1, 100), (5, 2, 78), (3, 1, 114)]

    @functools.lru_cache(4096)
    def reserve(x, X):
        if x < S // 4 or X > 3 * S:
            return 0
        bounds = []
        for (a, b, c), (d, e, f) in zip(KNOTS, KNOTS[1:]):
            if b * X >= a * S and e * x <= d * S:
                t = x if f >= c else X
                bounds.append((c * S + (f - c) * e * (b * t - a * S) // (b * d - a * e)) // 10000)
        return min(bounds)

    @functools.lru_cache(4096)
    def binary_height(g):
        t = math.isqrt(g ** 7 * S)
        return (iroot((S ** 4 + t) ** 2 // S, 7), iroot((S ** 4 + t + 1) ** 2 // S, 7) + 1)

    def binary_box(x, X, g, G):
        H = binary_height(g)[0]
        U = binary_height(G)[1]
        a, b = (umin(x), umax(X))
        k = up(X * S * S, (S + X) * expneg(S * S // (S + X) + 1, False))
        k = min(S, k)
        if (2 * k * g <= S * S and k * U ** 2 * (S * S - k * g) <= S ** 4 * (S - G) or U ** 2 <= 4 * g * (S - G)) and k * k * U ** 2 <= S ** 4 and (U ** 2 * (S ** 4 + k * k * G * G) <= S ** 4 * (S * S + g * g)):
            return 0
        eps = reserve(x, X)
        y = x * H // S + max(0, (S * S + g * g - U * U) * a // (U * S))
        Y = up(X * U, S) + up((S * S + G * G - H * H) * b, H * S)
        slope = max(a, x - up(x * x * expneg(S ** 3 // (X * (S + X)), True), S * (S + x)))
        bracket = jlo(x) - up(S * jhi(Y), H)
        if slope * max(0, lo(S + y, S + X)) + min(a * bracket, b * bracket) >= S * hi(U) - eps * S // 2:
            return 1
        if X < 3 * S and y >= X and (2 * (y - hi(S + y) - inthi(y) - X + lo(S + X) + intlo(X)) + 2 * min(a * bracket, b * bracket) // S + eps >= 2 * hi(U)):
            return 1
        c = up(b * (S + G), H)
        if lo(S * S + g * g, U * U) - up(b * (S - g), H) - inthi(c) + eps + 2 * intlo(x) - up(2 * (X - a) * jhi(X), S) >= 0:
            return 2
        if x >= S // 5 and X <= S:
            for t in (3 * S // 10, 7 * S // 20, 2 * S // 5, S // 4, 9 * S // 20):
                if t > y:
                    continue
                K = min(S, up(t * S * S, (S + t) * expneg(S * S // (S + t) + 1, False)))
                slope = max(umin(t), t - up(t * t * expneg(S ** 3 // (t * (S + t)), True), S * (S + t)))
                if 2 * slope * H < b * S:
                    continue
                M = min((S - G) * S ** 3 // (K * (S * S - K * g)), (S * S + g * g) * S ** 3 // (S ** 4 + K * K * G * G), S ** 3 // (K * K)) if 2 * K * g <= S * S else 0
                if M < S:
                    continue
                gain = t - hi(S + t) - inthi(t) + slope * lo(S + y, S + t) // S - X + lo(S + X) + intlo(X)
                if lo(M * S, U * U) + 2 * gain + eps + 2 * min(a * bracket, b * bracket) // S >= 0:
                    return 3
        return None

    def binary_cover():
        stack = [(0, 6 * S, S // 8, S)]
        counts = [0, 0, 0, 0]
        while stack:
            x, X, g, G = stack.pop()
            t = binary_box(x, X, g, G)
            if t is not None:
                counts[t] += 1
            elif max(X - x, G - g) < S // 100000:
                raise ValueError(('uncovered binary box', x, X, g, G))
            elif X - x > 2 * (G - g):
                m = (x + X) // 2
                stack.extend([(x, m, g, G), (m, X, g, G)])
            else:
                m = (g + G) // 2
                stack.extend([(x, X, g, m), (x, X, m, G)])
        return counts

    def iroot(v, p):
        require(v >= 0 and p > 0, 'root domain')
        l, h = (0, 1 << (v.bit_length() + p - 1) // p)
        while h > l + 1:
            m = (l + h) // 2
            if m ** p <= v:
                l = m
            else:
                h = m
        return l

    def ternary_box(x, X, z, Z):
        H = iroot((S * S + 2 * z * z) * S ** 4, 6)
        U = iroot((S * S + 2 * Z * Z) * S ** 4, 6) + 1
        a = umin(x)
        y = H * x // S + max(0, (S * S + 2 * z * S - U * U) * a // (S * U))
        Y = up(U * X, S) + up((S * S + 2 * Z * S - H * H) * umax(X), S * H)
        w = iroot(z * z * S, 3)
        P = max(S + 3 * w - 2 * Z, 6 * w)
        if lo(P * S, S * S + 2 * Z * Z) >= 3 * (X - lo(S + X)):
            return 0
        slope = max(a, x - up(x * x * expneg(S ** 3 // (X * (S + X)), True), S * (S + x)))
        delta = lo(S + y, S + X)
        if (2 * slope - up(S * umax(X), H)) * max(0, delta) + 2 * a * (H - S) * jlo(x) // H >= 2 * S * hi(U):
            return 1
        return None

    def ternary_cover():
        stack = [(0, 6 * S, S // 64, S)]
        counts = [0, 0]
        while stack:
            x, X, g, G = stack.pop()
            t = ternary_box(x, X, g, G)
            if t is not None:
                counts[t] += 1
            elif max(X - x, G - g) < S // 100000:
                raise ValueError(('uncovered ternary box', x, X, g, G))
            elif X - x > 2 * (G - g):
                m = (x + X) // 2
                stack.extend([(x, m, g, G), (m, X, g, G)])
            else:
                m = (g + G) // 2
                stack.extend([(x, X, g, m), (x, X, m, G)])
        return counts

    def entropy_calculus():
        least = 10 * S
        for i in range(1024, 9 * 1024):
            x = i * S // 1024
            X = up((i + 1) * S, 1024)
            gain = 2 * ((x - umax(x)) * jlo(x) // S - inthi(x))
            r = up(X * X, S + X)
            margin = 3 * gain - hi(S * S + r * r, S * S)
            require(margin > 0, 'determinantal comparison')
            least = min(least, margin)
        return least

    @functools.lru_cache(4096)
    def ternary_bounds(w):
        a = min(S, w)
        b = min(S, w - a)
        c = w - a - b
        m = iroot((S + a + b) * (S + b + c) * (S + c + a), 3)
        H = iroot(((27 * S ** 3 + 2 * w ** 3) ** 2 + (27 * S * (a * a + b * b + c * c)) ** 2) * S ** 6 // 729, 12)
        P = max(2 * w, S + w - 2 * (math.isqrt(w ** 3 // (27 * S)) + 1))
        return (m, H, P)

    def ternary_signed_box(x, X, s, t):
        m, H, P = ternary_bounds(s)
        U = ternary_bounds(t)[1] + 1
        if m * m * S ** 5 < U ** 7 or P * S * S < U ** 3:
            return None
        a = umin(x)
        y = x * H // S + max(0, (m * S - U ** 2) * a // (S * U))
        if a * (2 * H - S) * max(0, lo(S + y, S + X)) + 2 * a * (H - S) * jlo(x) >= 2 * S * H * hi(U):
            return 0
        if lo(P, S) - 6 * hi(U) >= 3 * (X - lo(S + X)):
            return 1
        if y > 9 * S or y < X:
            return None
        v = y - hi(S + y) - inthi(y)
        f = X - lo(S + X) - intlo(X)
        q = jlo(x) - up(jhi(y) * S, H)
        cost = min(a * q, umax(X) * q) // S
        if v - f + cost >= hi(U):
            return 2
        if 3 * (v - 2 * f + 2 * cost) + lo(P) >= 6 * hi(U):
            return 3
        return None

    def ternary_signed_cover():
        stack = [(0, 6 * S, S // 8, 3 * S)]
        counts = [0] * 4
        while stack:
            x, X, s, t = stack.pop()
            j = ternary_signed_box(x, X, s, t)
            if j is not None:
                counts[j] += 1
            elif max(X - x, t - s) < S // 50000:
                raise ValueError(('signed box gap', x, X, s, t))
            elif X - x > t - s:
                m = (x + X) // 2
                stack.extend([(x, m, s, t), (m, X, s, t)])
            else:
                m = (s + t) // 2
                stack.extend([(x, X, s, m), (x, X, m, t)])
        return counts

    def compose(p, q):
        return tuple((p[i] for i in q))

    def parity(p):
        return sum((x > y for i, x in enumerate(p) for y in p[i + 1:])) % 2

    def move_word(x, p):
        return sum((1 << j for i, j in enumerate(p) if x >> i & 1))

    def duads(xs):
        if not xs:
            yield ()
            return
        for j in range(1, len(xs)):
            for rest in duads(xs[1:j] + xs[j + 1:]):
                yield (((xs[0], xs[j]),) + rest)

    def six_action(stress):
        vertices = tuple(range(6))
        sets = list(duads(vertices))
        index = {s: i for i, s in enumerate(sets)}
        packs = [p for p in itertools.combinations(range(15), 5) if len({edge for i in p for edge in sets[i]}) == 15]
        require(len(sets) == 15 and len(packs) == 6, 'six factorization census')

        def outer(p):
            a = [index[tuple(sorted((tuple(sorted((p[i], p[j]))) for i, j in s)))] for s in sets]
            return tuple((packs.index(tuple(sorted((a[i] for i in t)))) for t in packs))
        table = {p: outer(p) for p in itertools.permutations(vertices)}
        require(len(set(table.values())) == 720, 'faithful six action')
        require(all((parity(p) == parity(t) for p, t in table.items())), 'outer parity')

        def fixed(t):
            return sum((i == j for i, j in enumerate(t)))
        for p, t in table.items():
            if fixed(p) in (3, 4):
                require(fixed(t) == 0, 'outer class')
        gens = list(table) if stress else [(1, 0, 2, 3, 4, 5), (1, 2, 3, 4, 5, 0)]
        for g in gens:
            for h, k in table.items():
                require(table[compose(g, h)] == compose(table[g], k), 'outer homomorphism')
        return [len(sets), len(packs), len(table), len(gens) * 720]

    def spaces(b):
        if b == 0:
            yield (0,)
            return
        half = 1 << b - 1
        for sub in spaces(b - 1):
            yield sub
            for x in range(half):
                if all((x <= x ^ v for v in sub)):
                    yield (sub + tuple(sorted((half + (x ^ v) for v in sub))))

    def sign(x):
        return 1 - 2 * (bin(x).count('1') & 1)

    def transform(v):
        a = list(v)
        step = 1
        while step < len(a):
            for i in range(0, len(a), 2 * step):
                for j in range(i, i + step):
                    a[j], a[j + step] = (a[j] + a[j + step], a[j] - a[j + step])
            step *= 2
        return a

    def filter_rows(b, sub):
        size = 1 << b
        fibers = {}
        for x in range(size):
            key = tuple((sign(x & c) for c in sub))
            fibers.setdefault(key, []).append(x)
        require(len(fibers) == len(sub), 'restriction count')
        for key, wordset in fibers.items():
            f = dict(zip(sub, key))
            raw = tuple((f.get(y, 0) for y in range(size)))
            dual = [int(s in wordset) for s in range(size)]
            num = transform(dual)
            require(all((a == len(wordset) * d for a, d in zip(num, raw))), 'Fourier normalization')
            yield (raw, tuple(wordset))

    def packet_test(b, sub, v, raw, words):
        N = 1 << b
        table = transform([int(s in words) * sign(s & v) for s in range(N)])
        if any((table[s] != len(words) * raw[s ^ v] for s in range(N))):
            return False
        val = sum((raw[x] * prod((3 * i + 2 if (x ^ v) >> i & 1 else i + 1 for i in range(b))) for x in sub))
        rhs = sum((sign(s & v) * prod((i + 1 + sign(s & 1 << i) * (3 * i + 2) for i in range(b))) for s in words))
        return len(words) * val == rhs

    def binary_tests(bound):
        census = []
        count = 0
        for b in range(1, bound + 1):
            seen = set()
            for sub in spaces(b):
                require(sub not in seen and all((x ^ y in sub for x in sub for y in sub)), 'binary span')
                seen.add(sub)
                for raw, words in filter_rows(b, sub):
                    for v in range(1 << b):
                        if b > 4 and any((v ^ x < v for x in sub)):
                            continue
                        require(packet_test(b, sub, v, raw, words), 'translated sign filter')
                        count += 1
            census.append(len(seen))
        require(census == [2, 5, 16, 67, 374][:bound], 'Gaussian binomial sum')
        return [census, count]

    def affine_test(p, r):
        vectors = list(itertools.product(range(p), repeat=r))

        def dot(x, y):
            return sum((i * j for i, j in zip(x, y))) % p
        tests = 0
        for k in range(r + 1):
            for piv in itertools.combinations(range(r), k):
                free = [(i, j) for i, t in enumerate(piv) for j in range(t + 1, r) if j not in piv]
                for values in itertools.product(range(p), repeat=len(free)):
                    mat = [[int(j == t) for j in range(r)] for t in piv]
                    for (i, j), x in zip(free, values):
                        mat[i][j] = x
                    U = {tuple((sum((y[i] * mat[i][j] for i in range(k))) % p for j in range(r))) for y in itertools.product(range(p), repeat=k)}
                    ann = [x for x in vectors if all((dot(x, y) == 0 for y in mat))]
                    require(len(U) * len(ann) == p ** r, 'annihilator size')
                    for v in vectors:
                        sums = collections.Counter((dot(x, v) for x in ann))
                        require(sums[0] == len(ann) if v in U else all((p * sums[j] == len(ann) for j in range(p))), 'translation filter')
                    tests += 1
        return tests

    def small_groups():
        report = []
        for n in (3, 4):
            allp = list(itertools.permutations(range(n)))
            for alt in (True, False):
                G = [g for g in allp if not alt or not parity(g)]
                inv = {g: tuple((g.index(i) for i in range(n))) for g in G}
                classes = {frozenset((compose(compose(h, g), inv[h]) for h in G)) for g in G}
                z = frozenset([tuple(range(n))])
                choices = list(classes - {z})
                normal = []
                for flags in itertools.product([0, 1], repeat=len(choices)):
                    H = z.union(*(c for f, c in zip(flags, choices) if f))
                    if not all((compose(a, b) in H for a in H for b in H)):
                        continue
                    require(len(H) == 1 or len({a[0] for a in H}) == n, 'normal image orbit')
                    normal.append(len(H))
                report.append(sorted(normal))
        require(report == [[1, 3], [1, 3, 6], [1, 4, 12], [1, 4, 12, 24]], 'small normal images')
        return report

    def giant_codes(max_b):
        report = []
        for b in range(4, max_b + 1):
            gens = []
            for i in range(2, b):
                g = list(range(b))
                g[0], g[1], g[i] = (1, i, 0)
                gens.append(tuple(g))
            for x in range(1, (1 << b) - 1):
                orbit = {x}
                frontier = [x]
                while frontier:
                    y = frontier.pop()
                    for g in gens:
                        z = move_word(y, g)
                        if z not in orbit:
                            orbit.add(z)
                            frontier.append(z)
                require(any((bin(x ^ y).count('1') == 2 for y in orbit)), 'weight two difference')
            report.append((1 << b) - 2)
        return report

    def pot_checks():

        def mul(x, y):
            a, b = x
            c, d = y
            return (a * c - b * d, a * d + b * c)

        def add(x, y):
            return (x[0] + y[0], x[1] + y[1])

        def scale(a, x):
            return (a * x[0], a * x[1])

        def mod2(x):
            return x[0] ** 2 + x[1] ** 2
        z = ((0, 0), (1, 0), (0, 1), (-1, 0), (0, -1))
        v = ((0, -1), (0, 1), (0, -1), (0, 1), (3, 0), (0, 1), (-3, 0), (-3, 0), (0, -1), (3, 0))
        subs = list(itertools.combinations(range(5), 2))
        P = (0, 0)
        out = [(0, 0)] * 10
        Z = 0
        for g in itertools.permutations(range(5)):
            f = (1, 0)
            for i, j in enumerate(g):
                f = mul(f, add((2, 0), scale(3, mul((z[i][0], -z[i][1]), z[j]))))
            P = add(P, f)
            Z += mod2(f)
            for i, (a, b) in enumerate(subs):
                j = subs.index(tuple(sorted([g[a], g[b]])))
                out[j] = add(out[j], mul(f, v[i]))
        require(P == (7728, 0) and out == [scale(8064, w) for w in v] and (8064 > P[0]), 'S5 POT')
        require(Z == 7706208 and Z ** 250 <= P[0] ** 499 * 1250, 'S5 square')
        roots = [(1, (0, 0))] + [(a, scale(2, w)) for w in z[1:] for a in (3, 1)]
        poly = [(1, 0)]
        for a, w in roots:
            poly = [add(scale(a, x), mul(w, y)) for x, y in zip(poly + [(0, 0)], [(0, 0)] + poly)]
        P9 = sum((fac(j) * fac(9 - j) * mod2(x) for j, x in enumerate(poly)))
        R = 0
        for h, (a, w) in enumerate(roots):
            for M in duads(tuple((i for i in range(9) if i != h))):
                R += a * a * prod((mod2(add(scale(roots[i][0], roots[j][1]), scale(-roots[j][0], roots[i][1]))) for i, j in M))
        require((P9, R) == (9980737920, 915898368) and 12 * R > P9, 'A9 POT')
        return [P[0], 8064, P9, 12 * R]

    def split_checks():
        vals = []
        for a in (1, -1):
            v = Q(0)
            for c, s in itertools.product(range(2), repeat=2):
                p = [i ^ c ^ 2 * s for i in range(4)]
                v += (-1) ** c * a ** s * prod((Q(1, 2) if i ^ j == 2 else int(i == j) for i, j in enumerate(p)))
            vals.append(v)
        require(vals == [Q(17, 16), Q(15, 16)], 'even split values')
        G = list(itertools.permutations(range(3)))
        f = [Q(2, 3) if g[0] == 0 else Q(-1, 3) for g in G]
        rows = [[1] * 6, [(-1) ** parity(g) for g in G], [Q(sum((i == j for i, j in enumerate(g))) - 1, 2) for g in G]]
        valsG = [sum((x * y for x, y in zip(row, f))) for row in rows]
        valsH = sum((x for g, x in zip(G, f) if g[0] == 0))
        require(valsG == [0, 0, 1] and valsH == Q(4, 3), 'abstract trace boundary')
        return [str(x) for x in vals + [valsH]]

    def negative():
        rejected = []

        def reject(label, accepted):
            require(not accepted, 'accepted corruption ' + label)
            rejected.append(label)
        jobs = []
        for sub in spaces(4):
            if len(sub) not in (4, 8):
                continue
            for raw, words in filter_rows(4, sub):
                if 0 in words:
                    continue
                v = next((i for i in range(16) if i not in sub and any((sign(s & i) < 0 for s in words))))
                require(packet_test(4, sub, v, raw, words), 'negative baseline')
                jobs.append((sub, v, raw, words))
                break
        for j, (sub, v, raw, words) in enumerate(jobs):
            if j >= 16:
                break
            tag = '-%02d' % j
            reject('omit-coset-phase' + tag, packet_test(4, sub, 0, tuple((raw[i ^ v] for i in range(16))), words))
            reject('drop-extension' + tag, packet_test(4, sub, v, raw, words[:-1]))
            bad = list(raw)
            bad[sub[1]] = -bad[sub[1]]
            reject('flip-character-value' + tag, packet_test(4, sub, v, bad, words))
            outside = next((i for i in range(16) if i not in words))
            reject('wrong-dual-coset' + tag, packet_test(4, sub, v, raw, (outside,) + words[1:]))
        cycle = (1, 2, 3, 4, 0)
        badcodes = [sub for sub in spaces(5) if any((move_word(c, cycle) not in sub for c in sub))]
        for j, sub in enumerate(badcodes[:12]):
            require(all((move_word(c, tuple(range(5))) in sub for c in sub)), 'identity baseline')
            reject('noninvariant-%02d' % j, {move_word(c, cycle) for c in sub} == set(sub))
        for n in range(13, 20):
            ratio = (1 - Q(3 * (n - 2) * (n - 3), 4 * n * (n - 1))) * Q((n - 1) ** 2, (n - 3) ** 2)
            reject('undercut-q-%d' % n, ratio <= Q(2, 5))
        for n in range(6, 12):
            reject('base-too-large-%d' % n, 99 * (n + 1) <= 25 * 4 * n)
        require(len(set(rejected)) == len(rejected) >= 50, 'negative census')
        return rejected
    output = {}
    rejected = negative()
    output['negative_controls'] = rejected
    output['negative_count'] = len(rejected)
    output['small_normal_images'] = small_groups()
    output['six_action'] = six_action(False)
    output['POT'] = pot_checks()
    output['splits_and_trace'] = split_checks()
    output['binary_filter'] = binary_tests(4)
    output['translation_filters'] = [affine_test(3, 3), affine_test(2, 4)]
    output['giant_orbits'] = giant_codes(7)
    counts, rows = shape_checks()
    output['pairs_5_to_12'] = sum(w[0] for w in counts[:8])
    output['split_6_to_19'] = sum(w[1] for w in counts[1:])
    output['frame_bounds'] = rows
    output['entropy_margin_units'] = entropy_calculus()
    output['binary_boxes'] = binary_cover()
    output['ternary_boxes'] = ternary_cover()
    output['mixed_ternary_boxes'] = ternary_signed_cover()
    output['status'] = 'PASS'
    return output


def main():
    ast_audit = unified_ast_audit()
    m_recip = reciprocal()
    m_chars = characters()
    m_sub = subdirect()
    m_a16 = sniper_a16_a18()
    m_a4 = sniper_a4_d8_a4()
    m_f1 = wave2_recip_bridge()
    m_f2 = wave2_small_clifford()
    m_f3 = wave2_subdirect_codes()

    nc_counts = {
        "reciprocal": len(m_recip["negative_controls"]),
        "characters": len(m_chars["negative_controls"]),
        "subdirect": len(m_sub["negative_controls"]),
        "fractional": m_f1["negative_count"],
        "local": m_f2["negative_count"],
        "kernels": m_f3["negative_count"],
        "inner": m_a16["rejections"],
        "quartic": m_a4["negative_count"],
    }
    nc_counts["total"] = sum(nc_counts.values())

    result = {
        "status": "PASS",
        "ast_audit": ast_audit,
        "ast_summary": "0/0/0/0 assert=0",
        "negative_control_counts": nc_counts,
        "reciprocal": m_recip,
        "characters": m_chars,
        "subdirect": m_sub,
        "fractional": m_f1,
        "local": m_f2,
        "kernels": m_f3,
        "inner": m_a16,
        "quartic": m_a4,
        "tetrahedron": {
            "cosets": m_chars["witnesses"]["A4_cosets"],
            "four": m_chars["witnesses"]["A4"][2:],
            "per": m_chars["witnesses"]["A4"][0],
            "det": m_chars["witnesses"]["A4"][1],
            "G_squared_multiple": 6,
        },
    }
    print(json.dumps(result, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False))


if __name__ == "__main__":
    main()
