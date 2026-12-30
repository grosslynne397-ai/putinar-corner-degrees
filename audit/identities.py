"""Exact finite checks of the P13 identities. Run with python -B identities.py.

Only polynomial arithmetic over Q is used. The tests do not prove analytic
estimates, positivity on intervals, or the assertions for unbounded degrees.
"""

from sympy import Poly, QQ, Symbol, chebyshevt, chebyshevu
from sympy.polys.rings import ring


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def evaluate_cheb(fn, n, argument):
    """Evaluate SymPy's independent Chebyshev polynomial by Horner's rule."""
    z = Symbol("z")
    out = argument.ring.zero
    for c in Poly(fn(n, z), z).all_coeffs():
        out = out * argument + int(c)
    return out


def degree_xy(p):
    # y=t-x is an invertible linear change. Epsilon is a scalar parameter.
    return max((exponents[0] + exponents[1] for exponents in p), default=-1)


def check_dyadic():
    algebra, x, t, eps = ring("x,t,eps", QQ)
    y = t - x
    disk = 1 - x**2 - y**2
    gap = QQ(1, 2) * ((1 - x)**2 + (1 - y)**2 + disk + 1)
    require(gap == 2 - t, "quarter-disk gap")
    T, P, W, U = 1 - t, algebra.one, algebra.zero, algebra.one
    for k in range(6):
        d = 2**k
        require(T == evaluate_cheb(chebyshevt, d, 1-t), "T recurrence")
        require(U == evaluate_cheb(chebyshevu, d-1, 1-t), "U recurrence")
        require(1 - T == d**2*t*P, "first invariant")
        require(1 - P == t*W, "second invariant")
        require(1 - T**2 == t*(2-t)*U**2, "third invariant")
        require(tuple(map(degree_xy, (T, P, W, U))) == (d, d-1, d-2, d-1),
                "dyadic degree")

        a = QQ(1, 4*d)
        A, b = d*P, a*T
        require(t*(A**2+W) + 4*A*b == 1, "square coefficient")
        parts = [x*(A*y+b)**2, y*(A*x+b)**2, W*(x*y**2+y*x**2)]
        require(sum(parts) == x*y + b**2*t, "bivariate squares")
        rem = (eps - a**2)*t + a**2*t**2*(2-t)*U**2
        require(rem == (eps - b**2)*t, "Chebyshev remainder")
        lifted = [a**2*QQ(1, 2)*(t*U)**2*w
                  for w in ((1-x)**2, (1-y)**2, disk, algebra.one)]
        terms = parts + lifted + [(eps-a**2)*t, x**3, y**3]
        require(sum(terms) == x*y + x**3 + y**3 + eps*t, "P13 certificate")
        cap = max(map(degree_xy, terms))
        require(cap == 2*d+2, "weighted cap")
        print(f"D={d:2d}  T,P,W,U; square split; disk remainder; P13 cap {cap:2d}  OK")

        T, P, W, U = (2*T**2-1, QQ(1, 2)*P*(1+T),
                      W + QQ(d*d, 2)*P**2, 2*T*U)


def check_transfer():
    # F, q, and C are independent indeterminates; no sign or interval
    # assumptions are used by this algebraic test. Clear the denominator 4a.
    for n in (1, 2, 3, 5, 9):
        names = ["F", "q", "C", "a", "eps"] + [f"u{i}" for i in range(n)]
        _, F, q, C, a, eps, *u = ring(",".join(names), QQ)
        t = sum(u)
        norm = sum(z**2 for z in u)
        cube = sum(z*(t-z)**2 + 2*(t-z)*z**2 for z in u)
        require(cube == t**3 - sum(z**3 for z in u), "sum of cubes")
        square = sum(z*(z-2*a)**2 for z in u)
        require(square + cube == 4*a**2*t + t**3 - 4*a*norm,
                "module majorant")
        r = 1 - F**2
        R, H = 2*F**2 - F**4, 2*F**2 + F**4
        require(R == 1-r**2, "cutoff complement")
        correction = 2*F**2*(C*norm+q) + F**4*(C*norm-q)
        require(correction == R*q + C*H*norm, "signed correction")
        tail = 4*a*(eps*t - a**2*r**2) - C*H*(4*a**2*t+t**3)
        rhs = 4*a*(r**2*(q+a**2) + correction) + C*H*(square+cube) + tail
        require(rhs == 4*a*(q+eps*t), "full transfer")
        print(f"s={n:2d}  cube; majorant; cutoff; complete transfer (times 4a)  OK")


def check_one_sided():
    # Without the cubes, x*y+eps*x vanishes on the open edge x=0.
    # Any module representation would force its normal derivative there
    # to equal an SOS in y as a polynomial identity, hence also at y=-2*eps.
    _, x, y, eps = ring("x,y,eps", QQ)
    f = x*y + eps*x
    require(f.evaluate(x, 0) == 0, "edge zero")
    derivative = f.diff(x)
    require(derivative == y + eps, "edge derivative")
    require(derivative.compose(y, -2*eps) == -eps, "one-sided obstruction")
    print("One-sided xy+eps*x: normal derivative at y=-2*eps is -eps  OK")


if __name__ == "__main__":
    check_dyadic()
    check_transfer()
    check_one_sided()
    print("All finite checks passed over Q.")
