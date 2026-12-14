"""Corollary 4.3. Exhaust all digit words in the stated cases using integers."""
from itertools import product


def run():
    count = words = 0
    for K, w, L in product((256, 257, 8192), (2, 6, 258, 65538, 2**90 + 6), (1, 2, 4, 8)):
        R = w * ((4*K + w - 1)//w)
        assert R % w == 0 and 4*K <= R < 4*K + w
        den = R**(L-1)
        b = 0 if L == 1 else (2*K*den-1).bit_length()
        assert 2**b <= max(w, K)**(3*(L-1))
        scale = 2**b
        for bits in product((0, 1), repeat=L):
            words += 1
            v = scale * sum(c*R**(L-1-i) for i, c in enumerate(bits)) // den
            prefix = 0
            for j, digit in enumerate(bits):
                prefix = prefix*R + digit
                assert (prefix - digit) % w == 0
                assert K * abs(v*R**j - scale*prefix) <= scale
                count += 1
    print(f"Checked {words:,} digit words and {count:,} slot readings exactly.")
    print("K = 256, 257, 8192. w = 2, 6, 258, 65538, 2^90+6. L = 1, 2, 4, 8.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run()
