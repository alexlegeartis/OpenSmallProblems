# Lean replay: Borsuk's upper bound in dimension seven

`OSP.Borsuk.ThinCertificate.borsuk_seven_upper_forty_four`, in
`BorsukSevenThinRoot.lean`, applies to every subset of
`EuclideanSpace ℝ (Fin 7)` with squared pairwise distances at most 1.
It gives at most 44 classes with a common squared-distance bound strictly
below 1. No finite-set restriction or external geometric hypothesis is used.
The original unnormalized statement follows by scaling for positive diameter;
every nonempty set of diameter zero is a singleton.

The replay includes the small and high enclosing-radius cases, both
intermediate-radius support sizes, and all finite arithmetic certificates.
The proof's only reported axioms are `propext`, `Classical.choice`, and
`Quot.sound`.

Use Lean 4.33.1 and Mathlib commit
`0df444a360eaa60ab8c11dca51a86af692955474`. From that Mathlib checkout,
with its dependencies built or cached, run:

```sh
lake env python3 /absolute/path/to/this/package/verify.py
```

The script compiles all 236 local modules into a fresh temporary directory
and checks the final axiom report.
