"""Regenerate the five primitive vectors or audit their exact bytes and digests."""
import argparse
from hashlib import sha256
from second_zero import LOWER, UPPER
from zohre_zero_bound import WEIGHTS, family, system, vector_bytes, require, KNOTS


def audit(write):
    cases = family()
    triples = [tuple((2*s-1)**2 for s in row[:3]) for row in cases]
    vectors = [("h1",20,KNOTS), ("k1",19,KNOTS), ("g2",20,LOWER),
               ("h2",20,UPPER), ("k2",19,UPPER)]
    outputs = {"rows.csv": ("row,a,b,c,n,e\n" + "".join(
           ",".join(map(str,(i,*row))) + "\n" for i,row in enumerate(cases,1))).encode("ascii")}
    for name,m,knots in vectors:
        w,N,_ = system(triples[:m], knots)
        digits = [len(str(abs(wi))) for wi in w]
        print(name, f"{m-1} equations, {m} weights, nullity 1,",
              f"{min(digits)} to {max(digits)} digits, degree {N.degree()}")
        outputs[name+".txt"] = vector_bytes(w)
    outputs["SHA256SUMS"] = "".join(
        f"{sha256(outputs[k]).hexdigest()}  {k}\n" for k in sorted(outputs)
    ).encode("ascii")
    if write:
        WEIGHTS.mkdir(exist_ok=True)
    for name, data in outputs.items():
        path = WEIGHTS / name
        if write:
            path.write_bytes(data)
        require(path.read_bytes() == data, "changed file " + name)
    print(outputs["SHA256SUMS"].decode("ascii"),end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="overwrite distributed vectors, row table and manifest")
    audit(parser.parse_args().write)
