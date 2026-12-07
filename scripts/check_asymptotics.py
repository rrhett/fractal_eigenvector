"""Quick numerical check of 2 - rho_{n+1}, V_n - 2/pi, V_n - B_n, and |B_n - 2/pi|."""
import math
from decimal import Decimal, getcontext

getcontext().prec = 60

def C(n, x):
    v = Decimal(1)
    for _ in range(n):
        v = x * v * v - 1
    return v

def find_rho(n):
    # Bisection on [1, 2] where C_n(rho_{n-1}) < 0 and C_n(2) >= 1
    lo, hi = Decimal(1), Decimal(2)
    if n == 1:
        return Decimal(1)
    # Tighter lower bracket: rho_{n-1}
    lo = Decimal(2) - Decimal(4) ** (-(n - 2)) if n >= 3 else Decimal(1)
    if C(n, lo) >= 0:
        lo = Decimal(1)
    for _ in range(220):
        mid = (lo + hi) / 2
        if C(n, mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2

def main():
    two_div_pi = Decimal(2) / Decimal(str(math.pi))
    # High-precision pi via Machin
    def atan(x):
        s, term, x2, k = x, x, x * x, 1
        while abs(term) > Decimal(10) ** (-55):
            term = -term * x2
            k += 2
            s += term / k
        return s
    pi = 4 * (4 * atan(Decimal(1) / 5) - atan(Decimal(1) / 239))
    two_div_pi = Decimal(2) / pi

    print(f"{'n':>3} | {'(2-rho_{n+1})*4^n':>18} | {'(V_n-2/pi)*4^n':>16} | {'(V_n-B_n)*4^n/n':>16} | {'(B_n-2/pi)*4^n':>16}")
    print("-" * 82)
    v = []
    vk = Decimal(0)
    V = Decimal(1)
    for n in range(1, 16):
        vk = (Decimal(2) + vk).sqrt()
        v.append(vk)
        V *= vk / 2
        rho = find_rho(n + 1)
        b = Decimal(0)
        B = Decimal(1)
        for _ in range(n):
            b = (rho + b).sqrt()
            B *= b / 2
        f4 = Decimal(4) ** n
        print(f"{n:3d} | {float((2 - rho) * f4):18.8f} | {float((V - two_div_pi) * f4):16.8f} | {float((V - B) * f4 / n):16.8f} | {float((B - two_div_pi) * f4):16.8f}")

if __name__ == "__main__":
    main()
