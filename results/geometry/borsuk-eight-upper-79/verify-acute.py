from fractions import Fraction


def products(last):
    # f[m] is the least number of labels for horizontal dimension m.
    f = [1]
    for m in range(1, last + 1):
        choices = [2 * f[m - 1]]
        choices += [(2*j + 2**(j-1))*f[m-j] for j in range(6, m+1)]
        f.append(min(choices))
    return f


f = products(26)
assert [f[n-1]+1 for n in range(8, 15)] == [79, 145, 275, 533, 1047, 1937, 3433]
assert [f[n-1]+1 for n in range(15, 21)] == [6085, 11233, 20737, 39457, 75077, 145769]
assert all(f[n-1] < 2**(n-1)*Fraction(39, 64)**((n-1)//8) for n in range(20, 28))
assert Fraction(7-2, 2)**2 >= 7-1
# Schramm's explicit expression exceeds this conservative lower bound at n=20:
# ln(20)>5/2 follows from e<3 and 3^5<20^2.
assert 5*20*4*Fraction(13, 2)*Fraction(3, 2)**10 > 145769
print("Acute-block counts and the eight induction bases pass.")
