"""Compare the rounded input ordinates with the LMFDB file."""
from fractions import Fraction as Q
from pathlib import Path

# The input is the public LMFDB list, starting at index 1.
zeros = [(int(j), Q(x)) for j, x in
         (line.split() for line in Path(__file__).with_name("zeros.txt").read_text().splitlines())]
assert [j for j,x in zeros] == list(range(1,16))
given = [14135,21022,25011,30425,32935,37586,40919,43327,48005,49774,52970,56446]
err = max(abs(x-Q(t,1000)) for (_,x),t in zip(zeros,given))
assert err+Q(1,10**28) < Q(1,1000)
assert zeros[12][1]-Q(1,10**28)>59
print("First twelve ordinates within 0.001 and thirteenth above 59.")
print("Largest input rounding difference, rounded up to 9 decimals", -((-err*10**9)//1)/10**9)

