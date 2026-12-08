import DecagonPremises

open Set
namespace OSP.Decagon
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
def OrderCertificate0 : Prop :=
  ∀ (d01 d02 d03 d04 d05 d06 d07 d08 d09 d12 d13 d14 d15 d16 d17 d18 d19 d23 d24 d25 d26 d27 d28 d29 d34 d35 d36 d37 d38 d39 d45 d46 d47 d48 d49 d56 d57 d58 d59 d67 d68 d69 d78 d79 d89 : ℝ),
    (d01 < d02) →
    (d12 < d02) →
    (d01 < d03) →
    (d13 < d03) →
    (d01 < d04) →
    (d14 < d04) →
    (d02 < d03) →
    (d23 < d03) →
    (d02 < d04) →
    (d24 < d04) →
    (d03 < d04) →
    (d34 < d04) →
    (d12 < d13) →
    (d23 < d13) →
    (d12 < d14) →
    (d24 < d14) →
    (d13 < d14) →
    (d34 < d14) →
    (d23 < d24) →
    (d34 < d24) →
    (d45 < d46) →
    (d45 < d47) →
    (d57 < d47) →
    (d45 < d48) →
    (d58 < d48) →
    (d46 < d47) →
    (d67 < d47) →
    (d46 < d48) →
    (d68 < d48) →
    (d47 < d48) →
    (d78 < d48) →
    (d67 < d57) →
    (d68 < d58) →
    (d78 < d58) →
    (d78 < d68) →
    (d09 < d08) →
    (d05 = d01 ∨ d05 = d02 ∨ d05 = d03 ∨ d05 = d04) →
    (d06 = d01 ∨ d06 = d02 ∨ d06 = d03 ∨ d06 = d04) →
    (d07 = d01 ∨ d07 = d02 ∨ d07 = d03 ∨ d07 = d04) →
    (d08 = d01 ∨ d08 = d02 ∨ d08 = d03 ∨ d08 = d04) →
    (d01 = d02 ∨ d01 = d03 ∨ d01 = d05 ∨ d01 = d06 ∨ d02 = d03 ∨ d02 = d05 ∨ d02 = d06 ∨ d03 = d05 ∨ d03 = d06 ∨ d05 = d06) →
    (d01 = d02 ∨ d01 = d03 ∨ d01 = d05 ∨ d01 = d08 ∨ d02 = d03 ∨ d02 = d05 ∨ d02 = d08 ∨ d03 = d05 ∨ d03 = d08 ∨ d05 = d08) →
    (d01 = d02 ∨ d01 = d03 ∨ d01 = d06 ∨ d01 = d07 ∨ d02 = d03 ∨ d02 = d06 ∨ d02 = d07 ∨ d03 = d06 ∨ d03 = d07 ∨ d06 = d07) →
    (d04 = d06 ∨ d04 = d07 ∨ d04 = d08 ∨ d04 = d09 ∨ d06 = d07 ∨ d06 = d08 ∨ d06 = d09 ∨ d07 = d08 ∨ d07 = d09 ∨ d08 = d09) →
    (d05 = d06 ∨ d05 = d07 ∨ d05 = d08 ∨ d05 = d09 ∨ d06 = d07 ∨ d06 = d08 ∨ d06 = d09 ∨ d07 = d08 ∨ d07 = d09 ∨ d08 = d09) →
    (d12 = d13 ∨ d12 = d14 ∨ d12 = d15 ∨ d12 = d16 ∨ d13 = d14 ∨ d13 = d15 ∨ d13 = d16 ∨ d14 = d15 ∨ d14 = d16 ∨ d15 = d16) →
    (d12 = d13 ∨ d12 = d14 ∨ d12 = d15 ∨ d12 = d17 ∨ d13 = d14 ∨ d13 = d15 ∨ d13 = d17 ∨ d14 = d15 ∨ d14 = d17 ∨ d15 = d17) →
    (d12 = d13 ∨ d12 = d14 ∨ d12 = d15 ∨ d12 = d18 ∨ d13 = d14 ∨ d13 = d15 ∨ d13 = d18 ∨ d14 = d15 ∨ d14 = d18 ∨ d15 = d18) →
    (d12 = d13 ∨ d12 = d14 ∨ d12 = d16 ∨ d12 = d18 ∨ d13 = d14 ∨ d13 = d16 ∨ d13 = d18 ∨ d14 = d16 ∨ d14 = d18 ∨ d16 = d18) →
    (d12 = d13 ∨ d12 = d15 ∨ d12 = d16 ∨ d12 = d17 ∨ d13 = d15 ∨ d13 = d16 ∨ d13 = d17 ∨ d15 = d16 ∨ d15 = d17 ∨ d16 = d17) →
    (d02 = d12 ∨ d02 = d26 ∨ d02 = d27 ∨ d02 = d28 ∨ d12 = d26 ∨ d12 = d27 ∨ d12 = d28 ∨ d26 = d27 ∨ d26 = d28 ∨ d27 = d28) →
    (d02 = d12 ∨ d02 = d26 ∨ d02 = d28 ∨ d02 = d29 ∨ d12 = d26 ∨ d12 = d28 ∨ d12 = d29 ∨ d26 = d28 ∨ d26 = d29 ∨ d28 = d29) →
    (d02 = d12 ∨ d02 = d27 ∨ d02 = d28 ∨ d02 = d29 ∨ d12 = d27 ∨ d12 = d28 ∨ d12 = d29 ∨ d27 = d28 ∨ d27 = d29 ∨ d28 = d29) →
    (d23 = d24 ∨ d23 = d25 ∨ d23 = d26 ∨ d23 = d28 ∨ d24 = d25 ∨ d24 = d26 ∨ d24 = d28 ∨ d25 = d26 ∨ d25 = d28 ∨ d26 = d28) →
    (d03 = d13 ∨ d03 = d23 ∨ d03 = d36 ∨ d03 = d38 ∨ d13 = d23 ∨ d13 = d36 ∨ d13 = d38 ∨ d23 = d36 ∨ d23 = d38 ∨ d36 = d38) →
    (d03 = d13 ∨ d03 = d23 ∨ d03 = d37 ∨ d03 = d38 ∨ d13 = d23 ∨ d13 = d37 ∨ d13 = d38 ∨ d23 = d37 ∨ d23 = d38 ∨ d37 = d38) →
    (d03 = d13 ∨ d03 = d23 ∨ d03 = d38 ∨ d03 = d39 ∨ d13 = d23 ∨ d13 = d38 ∨ d13 = d39 ∨ d23 = d38 ∨ d23 = d39 ∨ d38 = d39) →
    (d03 = d23 ∨ d03 = d36 ∨ d03 = d38 ∨ d03 = d39 ∨ d23 = d36 ∨ d23 = d38 ∨ d23 = d39 ∨ d36 = d38 ∨ d36 = d39 ∨ d38 = d39) →
    (d03 = d34 ∨ d03 = d36 ∨ d03 = d38 ∨ d03 = d39 ∨ d34 = d36 ∨ d34 = d38 ∨ d34 = d39 ∨ d36 = d38 ∨ d36 = d39 ∨ d38 = d39) →
    (d13 = d23 ∨ d13 = d36 ∨ d13 = d37 ∨ d13 = d38 ∨ d23 = d36 ∨ d23 = d37 ∨ d23 = d38 ∨ d36 = d37 ∨ d36 = d38 ∨ d37 = d38) →
    (d04 = d14 ∨ d04 = d24 ∨ d04 = d34 ∨ d04 = d47 ∨ d14 = d24 ∨ d14 = d34 ∨ d14 = d47 ∨ d24 = d34 ∨ d24 = d47 ∨ d34 = d47) →
    (d04 = d14 ∨ d04 = d24 ∨ d04 = d34 ∨ d04 = d48 ∨ d14 = d24 ∨ d14 = d34 ∨ d14 = d48 ∨ d24 = d34 ∨ d24 = d48 ∨ d34 = d48) →
    (d04 = d14 ∨ d04 = d24 ∨ d04 = d34 ∨ d04 = d49 ∨ d14 = d24 ∨ d14 = d34 ∨ d14 = d49 ∨ d24 = d34 ∨ d24 = d49 ∨ d34 = d49) →
    (d04 = d14 ∨ d04 = d24 ∨ d04 = d45 ∨ d04 = d46 ∨ d14 = d24 ∨ d14 = d45 ∨ d14 = d46 ∨ d24 = d45 ∨ d24 = d46 ∨ d45 = d46) →
    (d04 = d45 ∨ d04 = d46 ∨ d04 = d47 ∨ d04 = d48 ∨ d45 = d46 ∨ d45 = d47 ∨ d45 = d48 ∨ d46 = d47 ∨ d46 = d48 ∨ d47 = d48) →
    (d45 = d46 ∨ d45 = d47 ∨ d45 = d48 ∨ d45 = d49 ∨ d46 = d47 ∨ d46 = d48 ∨ d46 = d49 ∨ d47 = d48 ∨ d47 = d49 ∨ d48 = d49) →
    (d27 = d37 ∨ d27 = d47 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d57 ∨ d37 = d67 ∨ d47 = d57 ∨ d47 = d67 ∨ d57 = d67) →
    (d08 = d38 ∨ d08 = d48 ∨ d08 = d68 ∨ d08 = d78 ∨ d38 = d48 ∨ d38 = d68 ∨ d38 = d78 ∨ d48 = d68 ∨ d48 = d78 ∨ d68 = d78) →
    (d28 = d38 ∨ d28 = d58 ∨ d28 = d68 ∨ d28 = d78 ∨ d38 = d58 ∨ d38 = d68 ∨ d38 = d78 ∨ d58 = d68 ∨ d58 = d78 ∨ d68 = d78) →
    (d28 = d48 ∨ d28 = d58 ∨ d28 = d68 ∨ d28 = d78 ∨ d48 = d58 ∨ d48 = d68 ∨ d48 = d78 ∨ d58 = d68 ∨ d58 = d78 ∨ d68 = d78) →
    (d38 = d48 ∨ d38 = d58 ∨ d38 = d68 ∨ d38 = d78 ∨ d48 = d58 ∨ d48 = d68 ∨ d48 = d78 ∨ d58 = d68 ∨ d58 = d78 ∨ d68 = d78) →
    (d39 = d49 ∨ d39 = d59 ∨ d39 = d69 ∨ d39 = d89 ∨ d49 = d59 ∨ d49 = d69 ∨ d49 = d89 ∨ d59 = d69 ∨ d59 = d89 ∨ d69 = d89) →
    (d39 = d49 ∨ d39 = d59 ∨ d39 = d79 ∨ d39 = d89 ∨ d49 = d59 ∨ d49 = d79 ∨ d49 = d89 ∨ d59 = d79 ∨ d59 = d89 ∨ d79 = d89) →
    (d49 = d59 ∨ d49 = d69 ∨ d49 = d79 ∨ d49 = d89 ∨ d59 = d69 ∨ d59 = d79 ∨ d59 = d89 ∨ d69 = d79 ∨ d69 = d89 ∨ d79 = d89) →
    (¬(d02 = d26 ∧ d03 = d36)) →
    (¬(d02 = d27 ∧ d03 = d37)) →
    (¬(d03 = d38 ∧ d04 = d48)) →
    (¬(d03 = d39 ∧ d04 = d49)) →
    (¬(d13 = d37 ∧ d14 = d47)) →
    (¬(d13 = d39 ∧ d14 = d49)) →
    (¬(d27 = d37 ∧ d28 = d38)) →
    (¬(d27 = d47 ∧ d28 = d48)) →
    (¬(d23 = d36 ∧ d24 = d46)) →
    (¬(d37 = d47 ∧ d38 = d48)) →
    (¬(d38 = d48 ∧ d39 = d49)) →
    (¬(d03 = d05 ∧ d23 = d25)) →
    (¬(d03 = d05 ∧ d39 = d59)) →
    (¬(d04 = d05 ∧ d14 = d15)) →
    (¬(d04 = d05 ∧ d49 = d59)) →
    (¬(d14 = d15 ∧ d24 = d25)) →
    (¬(d04 = d06 ∧ d14 = d16)) →
    (¬(d04 = d06 ∧ d24 = d26)) →
    (¬(d04 = d06 ∧ d49 = d69)) →
    (¬(d04 = d08 ∧ d14 = d18)) →
    (¬(d05 = d06 ∧ d15 = d16)) →
    (¬(d05 = d07 ∧ d15 = d17)) →
    (¬(d15 = d17 ∧ d59 = d79)) →
    (¬(d05 = d08 ∧ d15 = d18)) →
    (¬(d05 = d08 ∧ d25 = d28)) →
    (¬(d06 = d07 ∧ d16 = d17)) →
    (¬(d26 = d27 ∧ d36 = d37)) →
    (¬(d16 = d18 ∧ d26 = d28)) →
    (¬(d07 = d08 ∧ d79 = d89)) →
    (¬(d27 = d28 ∧ d37 = d38)) →
    (¬(d38 = d39 ∧ d48 = d49)) →
    (d15 = d12 → d05 < d02) →
    (d16 = d12 → d06 < d02) →
    (d18 = d12 → d08 < d02) →
    (d03 = d05 → d13 < d15) →
    (d15 = d13 → d05 < d03) →
    (d16 = d13 → d06 < d03) →
    (d04 = d05 → d14 < d15) →
    (d05 = d07 → d15 < d17) →
    (d05 = d08 → d15 < d18) →
    (¬(d06 ≤ d08 ∧ d18 ≤ d16)) →
    (d03 = d05 → d23 < d25) →
    (d03 = d36 → d02 < d26) →
    (d03 = d39 → d02 < d29) →
    (d04 = d06 → d24 < d26) →
    (d04 = d48 → d02 < d28) →
    (¬(d05 ≤ d02 ∧ d27 ≤ d57)) →
    (d27 = d57 → d02 < d05) →
    (¬(d05 ≤ d02 ∧ d28 ≤ d58)) →
    (d28 = d58 → d02 < d05) →
    (d05 = d08 → d25 < d28) →
    (d28 = d26 → d08 < d06) →
    (d07 = d09 → d27 < d29) →
    (d04 = d48 → d03 < d38) →
    (d04 = d49 → d03 < d39) →
    (¬(d05 ≤ d03 ∧ d37 ≤ d57)) →
    (d37 = d57 → d03 < d05) →
    (¬(d05 ≤ d03 ∧ d38 ≤ d58)) →
    (d38 = d58 → d03 < d05) →
    (d05 = d03 → d59 < d39) →
    (d38 = d68 → d03 < d06) →
    (d39 = d89 → d03 < d08) →
    (d05 = d04 → d59 < d49) →
    (d48 = d04 → d68 < d06) →
    (¬(d07 ≤ d04 ∧ d49 ≤ d79)) →
    (d07 = d04 → d79 < d49) →
    (d49 = d89 → d04 < d08) →
    (¬(d06 ≤ d05 ∧ d59 ≤ d69)) →
    (d59 = d79 → d05 < d07) →
    (d59 = d89 → d05 < d08) →
    (¬(d07 ≤ d06 ∧ d69 ≤ d79)) →
    (d07 = d06 → d79 < d69) →
    (d69 = d89 → d06 < d08) →
    (d79 = d89 → d07 < d08) →
    (d14 = d15 → d24 < d25) →
    (d27 = d26 → d17 < d16) →
    (d28 = d27 → d18 < d17) →
    (d37 = d36 → d17 < d16) →
    (d38 = d36 → d18 < d16) →
    (d38 = d37 → d18 < d17) →
    (d16 = d15 → d69 < d59) →
    (d59 = d79 → d15 < d17) →
    (d37 = d23 → d47 < d24) →
    (d39 = d23 → d49 < d24) →
    (d38 = d37 → d28 < d27) →
    (d28 = d29 → d38 < d39) →
    (¬(d26 ≤ d29 ∧ d49 ≤ d46)) →
    (¬(d27 ≤ d29 ∧ d49 ≤ d47)) →
    (d49 = d47 → d29 < d27) →
    (d26 = d25 → d69 < d59) →
    (d48 = d38 → d46 < d36) →
    (d36 = d39 → d46 < d49) →
    (d48 = d38 → d47 < d37) →
    (d38 = d39 → d48 < d49) →
    (d38 = d48 → d39 < d49) → False

theorem geometryCase0 (cert : OrderCertificate0) (p : Fin 10 → P) (hp : cyclicConvex p)
    (R : ℝ) (ball : ∀ i, q (p i) ≤ R) (h0 : q (p 0)=R) (h4 : q (p 4)=R) (h8 : q (p 8)=R)
    (hull : (0:P) ∈ convexHull ℝ ({p 0,p 4,p 8}:Set P))
    (hs : SmallPins p) : False := by
  obtain ⟨side0,side1,side2⟩ := normalizedSides p hp 8 (Or.inl ⟨by decide,by decide⟩) hull
  have H0 : lenP (p 0) (p 1) < lenP (p 0) (p 2) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1
  have H1 : lenP (p 1) (p 2) < lenP (p 0) (p 2) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).2
  have H2 : lenP (p 0) (p 1) < lenP (p 0) (p 3) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 1 3 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1
  have H3 : lenP (p 1) (p 3) < lenP (p 0) (p 3) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 1 3 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).2
  have H4 : lenP (p 0) (p 1) < lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 1 4 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1
  have H5 : lenP (p 1) (p 4) < lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 1 4 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).2
  have H6 : lenP (p 0) (p 2) < lenP (p 0) (p 3) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1
  have H7 : lenP (p 2) (p 3) < lenP (p 0) (p 3) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).2
  have H8 : lenP (p 0) (p 2) < lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 2 4 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1
  have H9 : lenP (p 2) (p 4) < lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 2 4 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).2
  have H10 : lenP (p 0) (p 3) < lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1
  have H11 : lenP (p 3) (p 4) < lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).2
  have H12 : lenP (p 1) (p 2) < lenP (p 1) (p 3) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 1 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1
  have H13 : lenP (p 2) (p 3) < lenP (p 1) (p 3) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 1 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).2
  have H14 : lenP (p 1) (p 2) < lenP (p 1) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 1 2 4 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1
  have H15 : lenP (p 2) (p 4) < lenP (p 1) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 1 2 4 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).2
  have H16 : lenP (p 1) (p 3) < lenP (p 1) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 1 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1
  have H17 : lenP (p 3) (p 4) < lenP (p 1) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 1 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).2
  have H18 : lenP (p 2) (p 3) < lenP (p 2) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 2 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1
  have H19 : lenP (p 3) (p 4) < lenP (p 2) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 2 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).2
  have H20 : lenP (p 4) (p 5) < lenP (p 4) (p 6) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 5 6 R h4 h8 (ball 5) side1 (by decide) (by decide) (by decide)).1
  have H22 : lenP (p 4) (p 5) < lenP (p 4) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 5 7 R h4 h8 (ball 5) side1 (by decide) (by decide) (by decide)).1
  have H23 : lenP (p 5) (p 7) < lenP (p 4) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 5 7 R h4 h8 (ball 5) side1 (by decide) (by decide) (by decide)).2
  have H24 : lenP (p 4) (p 5) < lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 5 8 R h4 h8 (ball 5) side1 (by decide) (by decide) (by decide)).1
  have H25 : lenP (p 5) (p 8) < lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 5 8 R h4 h8 (ball 5) side1 (by decide) (by decide) (by decide)).2
  have H26 : lenP (p 4) (p 6) < lenP (p 4) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 6 7 R h4 h8 (ball 6) side1 (by decide) (by decide) (by decide)).1
  have H27 : lenP (p 6) (p 7) < lenP (p 4) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 6 7 R h4 h8 (ball 6) side1 (by decide) (by decide) (by decide)).2
  have H28 : lenP (p 4) (p 6) < lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 6 8 R h4 h8 (ball 6) side1 (by decide) (by decide) (by decide)).1
  have H29 : lenP (p 6) (p 8) < lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 6 8 R h4 h8 (ball 6) side1 (by decide) (by decide) (by decide)).2
  have H30 : lenP (p 4) (p 7) < lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 7 8 R h4 h8 (ball 7) side1 (by decide) (by decide) (by decide)).1
  have H31 : lenP (p 7) (p 8) < lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 4 7 8 R h4 h8 (ball 7) side1 (by decide) (by decide) (by decide)).2
  have H33 : lenP (p 6) (p 7) < lenP (p 5) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 5 6 7 R h4 h8 (ball 6) side1 (by decide) (by decide) (by decide)).2
  have H35 : lenP (p 6) (p 8) < lenP (p 5) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 5 6 8 R h4 h8 (ball 6) side1 (by decide) (by decide) (by decide)).2
  have H37 : lenP (p 7) (p 8) < lenP (p 5) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 5 7 8 R h4 h8 (ball 7) side1 (by decide) (by decide) (by decide)).2
  have H39 : lenP (p 7) (p 8) < lenP (p 6) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 8 6 7 8 R h4 h8 (ball 7) side1 (by decide) (by decide) (by decide)).2
  have H41 : lenP (p 0) (p 9) < lenP (p 0) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 8 0 8 9 0 R h8 h0 (ball 9) side2 (by decide) (by decide) (by decide)).2
  have H42 : lenP (p 0) (p 5) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 5 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H43 : lenP (p 0) (p 6) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 6 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H44 : lenP (p 0) (p 7) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 7 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H45 : lenP (p 0) (p 8) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 8 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H62 : lenP (p 0) (p 1) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 6) := by
    simpa only [lenPSymm] using hs 0 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H64 : lenP (p 0) (p 1) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 8) := by
    simpa only [lenPSymm] using hs 0 1 2 3 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H66 : lenP (p 0) (p 1) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using hs 0 1 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H181 : lenP (p 0) (p 4) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 9) := by
    simpa only [lenPSymm] using hs 0 4 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H182 : lenP (p 0) (p 5) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 9) := by
    simpa only [lenPSymm] using hs 0 5 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H253 : lenP (p 1) (p 2) = lenP (p 1) (p 3) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 6) := by
    simpa only [lenPSymm] using hs 1 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H254 : lenP (p 1) (p 2) = lenP (p 1) (p 3) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 7) := by
    simpa only [lenPSymm] using hs 1 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H255 : lenP (p 1) (p 2) = lenP (p 1) (p 3) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 8) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 8) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 8) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 8) := by
    simpa only [lenPSymm] using hs 1 2 3 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H258 : lenP (p 1) (p 2) = lenP (p 1) (p 3) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 8) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 8) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 8) ∨ lenP (p 1) (p 6) = lenP (p 1) (p 8) := by
    simpa only [lenPSymm] using hs 1 2 3 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H263 : lenP (p 1) (p 2) = lenP (p 1) (p 3) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 6) = lenP (p 1) (p 7) := by
    simpa only [lenPSymm] using hs 1 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H340 : lenP (p 0) (p 2) = lenP (p 1) (p 2) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 6) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 7) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 8) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 6) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 7) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 8) ∨ lenP (p 2) (p 6) = lenP (p 2) (p 7) ∨ lenP (p 2) (p 6) = lenP (p 2) (p 8) ∨ lenP (p 2) (p 7) = lenP (p 2) (p 8) := by
    simpa only [lenPSymm] using hs 2 0 1 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H342 : lenP (p 0) (p 2) = lenP (p 1) (p 2) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 6) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 8) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 9) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 6) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 8) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 9) ∨ lenP (p 2) (p 6) = lenP (p 2) (p 8) ∨ lenP (p 2) (p 6) = lenP (p 2) (p 9) ∨ lenP (p 2) (p 8) = lenP (p 2) (p 9) := by
    simpa only [lenPSymm] using hs 2 0 1 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H343 : lenP (p 0) (p 2) = lenP (p 1) (p 2) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 7) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 8) ∨ lenP (p 0) (p 2) = lenP (p 2) (p 9) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 7) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 8) ∨ lenP (p 1) (p 2) = lenP (p 2) (p 9) ∨ lenP (p 2) (p 7) = lenP (p 2) (p 8) ∨ lenP (p 2) (p 7) = lenP (p 2) (p 9) ∨ lenP (p 2) (p 8) = lenP (p 2) (p 9) := by
    simpa only [lenPSymm] using hs 2 0 1 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H415 : lenP (p 2) (p 3) = lenP (p 2) (p 4) ∨ lenP (p 2) (p 3) = lenP (p 2) (p 5) ∨ lenP (p 2) (p 3) = lenP (p 2) (p 6) ∨ lenP (p 2) (p 3) = lenP (p 2) (p 8) ∨ lenP (p 2) (p 4) = lenP (p 2) (p 5) ∨ lenP (p 2) (p 4) = lenP (p 2) (p 6) ∨ lenP (p 2) (p 4) = lenP (p 2) (p 8) ∨ lenP (p 2) (p 5) = lenP (p 2) (p 6) ∨ lenP (p 2) (p 5) = lenP (p 2) (p 8) ∨ lenP (p 2) (p 6) = lenP (p 2) (p 8) := by
    simpa only [lenPSymm] using hs 2 3 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H445 : lenP (p 0) (p 3) = lenP (p 1) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 6) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 1) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 6) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 6) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 3) (p 6) = lenP (p 3) (p 8) := by
    simpa only [lenPSymm] using hs 3 0 1 2 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H447 : lenP (p 0) (p 3) = lenP (p 1) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 1) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 7) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 7) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 3) (p 7) = lenP (p 3) (p 8) := by
    simpa only [lenPSymm] using hs 3 0 1 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H449 : lenP (p 0) (p 3) = lenP (p 1) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 1) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 3) (p 8) = lenP (p 3) (p 9) := by
    simpa only [lenPSymm] using hs 3 0 1 2 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H488 : lenP (p 0) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 6) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 6) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 3) (p 6) = lenP (p 3) (p 8) ∨ lenP (p 3) (p 6) = lenP (p 3) (p 9) ∨ lenP (p 3) (p 8) = lenP (p 3) (p 9) := by
    simpa only [lenPSymm] using hs 3 0 2 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H498 : lenP (p 0) (p 3) = lenP (p 3) (p 4) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 6) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 3) (p 4) = lenP (p 3) (p 6) ∨ lenP (p 3) (p 4) = lenP (p 3) (p 8) ∨ lenP (p 3) (p 4) = lenP (p 3) (p 9) ∨ lenP (p 3) (p 6) = lenP (p 3) (p 8) ∨ lenP (p 3) (p 6) = lenP (p 3) (p 9) ∨ lenP (p 3) (p 8) = lenP (p 3) (p 9) := by
    simpa only [lenPSymm] using hs 3 0 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H521 : lenP (p 1) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 6) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 7) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 6) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 7) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 8) ∨ lenP (p 3) (p 6) = lenP (p 3) (p 7) ∨ lenP (p 3) (p 6) = lenP (p 3) (p 8) ∨ lenP (p 3) (p 7) = lenP (p 3) (p 8) := by
    simpa only [lenPSymm] using hs 3 1 2 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H563 : lenP (p 0) (p 4) = lenP (p 1) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 7) ∨ lenP (p 1) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 4) (p 7) ∨ lenP (p 2) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 2) (p 4) = lenP (p 4) (p 7) ∨ lenP (p 3) (p 4) = lenP (p 4) (p 7) := by
    simpa only [lenPSymm] using hs 4 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H564 : lenP (p 0) (p 4) = lenP (p 1) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 8) ∨ lenP (p 1) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 2) (p 4) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 4) = lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using hs 4 0 1 2 3 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H565 : lenP (p 0) (p 4) = lenP (p 1) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 9) ∨ lenP (p 1) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 2) (p 4) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 4) = lenP (p 4) (p 9) := by
    simpa only [lenPSymm] using hs 4 0 1 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H566 : lenP (p 0) (p 4) = lenP (p 1) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 5) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 6) ∨ lenP (p 1) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 4) (p 5) ∨ lenP (p 1) (p 4) = lenP (p 4) (p 6) ∨ lenP (p 2) (p 4) = lenP (p 4) (p 5) ∨ lenP (p 2) (p 4) = lenP (p 4) (p 6) ∨ lenP (p 4) (p 5) = lenP (p 4) (p 6) := by
    simpa only [lenPSymm] using hs 4 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H626 : lenP (p 0) (p 4) = lenP (p 4) (p 5) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 6) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 7) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 8) ∨ lenP (p 4) (p 5) = lenP (p 4) (p 6) ∨ lenP (p 4) (p 5) = lenP (p 4) (p 7) ∨ lenP (p 4) (p 5) = lenP (p 4) (p 8) ∨ lenP (p 4) (p 6) = lenP (p 4) (p 7) ∨ lenP (p 4) (p 6) = lenP (p 4) (p 8) ∨ lenP (p 4) (p 7) = lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using hs 4 0 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H686 : lenP (p 4) (p 5) = lenP (p 4) (p 6) ∨ lenP (p 4) (p 5) = lenP (p 4) (p 7) ∨ lenP (p 4) (p 5) = lenP (p 4) (p 8) ∨ lenP (p 4) (p 5) = lenP (p 4) (p 9) ∨ lenP (p 4) (p 6) = lenP (p 4) (p 7) ∨ lenP (p 4) (p 6) = lenP (p 4) (p 8) ∨ lenP (p 4) (p 6) = lenP (p 4) (p 9) ∨ lenP (p 4) (p 7) = lenP (p 4) (p 8) ∨ lenP (p 4) (p 7) = lenP (p 4) (p 9) ∨ lenP (p 4) (p 8) = lenP (p 4) (p 9) := by
    simpa only [lenPSymm] using hs 4 5 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1044 : lenP (p 2) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) := by
    simpa only [lenPSymm] using hs 7 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1123 : lenP (p 0) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1176 : lenP (p 2) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1180 : lenP (p 2) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1185 : lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1312 : lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 3 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1313 : lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 7) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 3 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1316 : lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 7) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 4 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1411 : ¬(lenP (p 0) (p 2) = lenP (p 2) (p 6) ∧ lenP (p 0) (p 3) = lenP (p 3) (p 6)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 6 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1425 : ¬(lenP (p 0) (p 2) = lenP (p 2) (p 7) ∧ lenP (p 0) (p 3) = lenP (p 3) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 7 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1447 : ¬(lenP (p 0) (p 3) = lenP (p 3) (p 8) ∧ lenP (p 0) (p 4) = lenP (p 4) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 8 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1470 : ¬(lenP (p 0) (p 3) = lenP (p 3) (p 9) ∧ lenP (p 0) (p 4) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 9 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1579 : ¬(lenP (p 1) (p 3) = lenP (p 3) (p 7) ∧ lenP (p 1) (p 4) = lenP (p 4) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 1 7 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1610 : ¬(lenP (p 1) (p 3) = lenP (p 3) (p 9) ∧ lenP (p 1) (p 4) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 1 9 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1650 : ¬(lenP (p 2) (p 7) = lenP (p 3) (p 7) ∧ lenP (p 2) (p 8) = lenP (p 3) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1671 : ¬(lenP (p 2) (p 7) = lenP (p 4) (p 7) ∧ lenP (p 2) (p 8) = lenP (p 4) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1690 : ¬(lenP (p 2) (p 3) = lenP (p 3) (p 6) ∧ lenP (p 2) (p 4) = lenP (p 4) (p 6)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 6 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1769 : ¬(lenP (p 3) (p 7) = lenP (p 4) (p 7) ∧ lenP (p 3) (p 8) = lenP (p 4) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1771 : ¬(lenP (p 3) (p 8) = lenP (p 4) (p 8) ∧ lenP (p 3) (p 9) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1773 : ¬(lenP (p 0) (p 3) = lenP (p 0) (p 5) ∧ lenP (p 2) (p 3) = lenP (p 2) (p 5)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 5 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1777 : ¬(lenP (p 0) (p 3) = lenP (p 0) (p 5) ∧ lenP (p 3) (p 9) = lenP (p 5) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 5 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1847 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 5) ∧ lenP (p 1) (p 4) = lenP (p 1) (p 5)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1853 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 5) ∧ lenP (p 4) (p 9) = lenP (p 5) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 5 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1854 : ¬(lenP (p 1) (p 4) = lenP (p 1) (p 5) ∧ lenP (p 2) (p 4) = lenP (p 2) (p 5)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 5 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1875 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 6) ∧ lenP (p 1) (p 4) = lenP (p 1) (p 6)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 6 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1876 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 6) ∧ lenP (p 2) (p 4) = lenP (p 2) (p 6)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 6 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1880 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 6) ∧ lenP (p 4) (p 9) = lenP (p 6) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 6 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1915 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 8) ∧ lenP (p 1) (p 4) = lenP (p 1) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 8 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1937 : ¬(lenP (p 0) (p 5) = lenP (p 0) (p 6) ∧ lenP (p 1) (p 5) = lenP (p 1) (p 6)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 6 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1965 : ¬(lenP (p 0) (p 5) = lenP (p 0) (p 7) ∧ lenP (p 1) (p 5) = lenP (p 1) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 7 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1975 : ¬(lenP (p 1) (p 5) = lenP (p 1) (p 7) ∧ lenP (p 5) (p 9) = lenP (p 7) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 7 1 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1987 : ¬(lenP (p 0) (p 5) = lenP (p 0) (p 8) ∧ lenP (p 1) (p 5) = lenP (p 1) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 8 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1988 : ¬(lenP (p 0) (p 5) = lenP (p 0) (p 8) ∧ lenP (p 2) (p 5) = lenP (p 2) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 8 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2015 : ¬(lenP (p 0) (p 6) = lenP (p 0) (p 7) ∧ lenP (p 1) (p 6) = lenP (p 1) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 7 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2028 : ¬(lenP (p 2) (p 6) = lenP (p 2) (p 7) ∧ lenP (p 3) (p 6) = lenP (p 3) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 7 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2049 : ¬(lenP (p 1) (p 6) = lenP (p 1) (p 8) ∧ lenP (p 2) (p 6) = lenP (p 2) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 8 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2086 : ¬(lenP (p 0) (p 7) = lenP (p 0) (p 8) ∧ lenP (p 7) (p 9) = lenP (p 8) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 7 8 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2093 : ¬(lenP (p 2) (p 7) = lenP (p 2) (p 8) ∧ lenP (p 3) (p 7) = lenP (p 3) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 7 8 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2147 : ¬(lenP (p 3) (p 8) = lenP (p 3) (p 9) ∧ lenP (p 4) (p 8) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 8 9 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2192 : lenP (p 1) (p 5) = lenP (p 1) (p 2) → lenP (p 0) (p 5) < lenP (p 0) (p 2) := by
    have H := (quadOrderCyclic p hp 0 1 2 5 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2204 : lenP (p 1) (p 6) = lenP (p 1) (p 2) → lenP (p 0) (p 6) < lenP (p 0) (p 2) := by
    have H := (quadOrderCyclic p hp 0 1 2 6 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2228 : lenP (p 1) (p 8) = lenP (p 1) (p 2) → lenP (p 0) (p 8) < lenP (p 0) (p 2) := by
    have H := (quadOrderCyclic p hp 0 1 2 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2261 : lenP (p 0) (p 3) = lenP (p 0) (p 5) → lenP (p 1) (p 3) < lenP (p 1) (p 5) := by
    have H := (quadOrderCyclic p hp 0 1 3 5 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2264 : lenP (p 1) (p 5) = lenP (p 1) (p 3) → lenP (p 0) (p 5) < lenP (p 0) (p 3) := by
    have H := (quadOrderCyclic p hp 0 1 3 5 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2276 : lenP (p 1) (p 6) = lenP (p 1) (p 3) → lenP (p 0) (p 6) < lenP (p 0) (p 3) := by
    have H := (quadOrderCyclic p hp 0 1 3 6 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2321 : lenP (p 0) (p 4) = lenP (p 0) (p 5) → lenP (p 1) (p 4) < lenP (p 1) (p 5) := by
    have H := (quadOrderCyclic p hp 0 1 4 5 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2393 : lenP (p 0) (p 5) = lenP (p 0) (p 7) → lenP (p 1) (p 5) < lenP (p 1) (p 7) := by
    have H := (quadOrderCyclic p hp 0 1 5 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2405 : lenP (p 0) (p 5) = lenP (p 0) (p 8) → lenP (p 1) (p 5) < lenP (p 1) (p 8) := by
    have H := (quadOrderCyclic p hp 0 1 5 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2439 : ¬(lenP (p 0) (p 6) ≤ lenP (p 0) (p 8) ∧ lenP (p 1) (p 8) ≤ lenP (p 1) (p 6)) := by
    have H := (quadOrderCyclic p hp 0 1 6 8 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2513 : lenP (p 0) (p 3) = lenP (p 0) (p 5) → lenP (p 2) (p 3) < lenP (p 2) (p 5) := by
    have H := (quadOrderCyclic p hp 0 2 3 5 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2520 : lenP (p 0) (p 3) = lenP (p 3) (p 6) → lenP (p 0) (p 2) < lenP (p 2) (p 6) := by
    have H := (quadOrderCyclic p hp 0 2 3 6 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2556 : lenP (p 0) (p 3) = lenP (p 3) (p 9) → lenP (p 0) (p 2) < lenP (p 2) (p 9) := by
    have H := (quadOrderCyclic p hp 0 2 3 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2585 : lenP (p 0) (p 4) = lenP (p 0) (p 6) → lenP (p 2) (p 4) < lenP (p 2) (p 6) := by
    have H := (quadOrderCyclic p hp 0 2 4 6 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2604 : lenP (p 0) (p 4) = lenP (p 4) (p 8) → lenP (p 0) (p 2) < lenP (p 2) (p 8) := by
    have H := (quadOrderCyclic p hp 0 2 4 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2637 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 2) ∧ lenP (p 2) (p 7) ≤ lenP (p 5) (p 7)) := by
    have H := (quadOrderCyclic p hp 0 2 5 7 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2642 : lenP (p 2) (p 7) = lenP (p 5) (p 7) → lenP (p 0) (p 2) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 2 5 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2649 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 2) ∧ lenP (p 2) (p 8) ≤ lenP (p 5) (p 8)) := by
    have H := (quadOrderCyclic p hp 0 2 5 8 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2654 : lenP (p 2) (p 8) = lenP (p 5) (p 8) → lenP (p 0) (p 2) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 2 5 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2657 : lenP (p 0) (p 5) = lenP (p 0) (p 8) → lenP (p 2) (p 5) < lenP (p 2) (p 8) := by
    have H := (quadOrderCyclic p hp 0 2 5 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2696 : lenP (p 2) (p 8) = lenP (p 2) (p 6) → lenP (p 0) (p 8) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 2 6 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2729 : lenP (p 0) (p 7) = lenP (p 0) (p 9) → lenP (p 2) (p 7) < lenP (p 2) (p 9) := by
    have H := (quadOrderCyclic p hp 0 2 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2784 : lenP (p 0) (p 4) = lenP (p 4) (p 8) → lenP (p 0) (p 3) < lenP (p 3) (p 8) := by
    have H := (quadOrderCyclic p hp 0 3 4 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2796 : lenP (p 0) (p 4) = lenP (p 4) (p 9) → lenP (p 0) (p 3) < lenP (p 3) (p 9) := by
    have H := (quadOrderCyclic p hp 0 3 4 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2817 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 3) ∧ lenP (p 3) (p 7) ≤ lenP (p 5) (p 7)) := by
    have H := (quadOrderCyclic p hp 0 3 5 7 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2822 : lenP (p 3) (p 7) = lenP (p 5) (p 7) → lenP (p 0) (p 3) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 3 5 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2829 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 3) ∧ lenP (p 3) (p 8) ≤ lenP (p 5) (p 8)) := by
    have H := (quadOrderCyclic p hp 0 3 5 8 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2834 : lenP (p 3) (p 8) = lenP (p 5) (p 8) → lenP (p 0) (p 3) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 3 5 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2843 : lenP (p 0) (p 5) = lenP (p 0) (p 3) → lenP (p 5) (p 9) < lenP (p 3) (p 9) := by
    have H := (quadOrderCyclic p hp 0 3 5 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2870 : lenP (p 3) (p 8) = lenP (p 6) (p 8) → lenP (p 0) (p 3) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 3 6 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2918 : lenP (p 3) (p 9) = lenP (p 8) (p 9) → lenP (p 0) (p 3) < lenP (p 0) (p 8) := by
    have H := (quadOrderCyclic p hp 0 3 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2963 : lenP (p 0) (p 5) = lenP (p 0) (p 4) → lenP (p 5) (p 9) < lenP (p 4) (p 9) := by
    have H := (quadOrderCyclic p hp 0 4 5 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2989 : lenP (p 4) (p 8) = lenP (p 0) (p 4) → lenP (p 6) (p 8) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 4 6 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3021 : ¬(lenP (p 0) (p 7) ≤ lenP (p 0) (p 4) ∧ lenP (p 4) (p 9) ≤ lenP (p 7) (p 9)) := by
    have H := (quadOrderCyclic p hp 0 4 7 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3023 : lenP (p 0) (p 7) = lenP (p 0) (p 4) → lenP (p 7) (p 9) < lenP (p 4) (p 9) := by
    have H := (quadOrderCyclic p hp 0 4 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3038 : lenP (p 4) (p 9) = lenP (p 8) (p 9) → lenP (p 0) (p 4) < lenP (p 0) (p 8) := by
    have H := (quadOrderCyclic p hp 0 4 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3069 : ¬(lenP (p 0) (p 6) ≤ lenP (p 0) (p 5) ∧ lenP (p 5) (p 9) ≤ lenP (p 6) (p 9)) := by
    have H := (quadOrderCyclic p hp 0 5 6 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3098 : lenP (p 5) (p 9) = lenP (p 7) (p 9) → lenP (p 0) (p 5) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 5 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3110 : lenP (p 5) (p 9) = lenP (p 8) (p 9) → lenP (p 0) (p 5) < lenP (p 0) (p 8) := by
    have H := (quadOrderCyclic p hp 0 5 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3129 : ¬(lenP (p 0) (p 7) ≤ lenP (p 0) (p 6) ∧ lenP (p 6) (p 9) ≤ lenP (p 7) (p 9)) := by
    have H := (quadOrderCyclic p hp 0 6 7 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3131 : lenP (p 0) (p 7) = lenP (p 0) (p 6) → lenP (p 7) (p 9) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 0 6 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3146 : lenP (p 6) (p 9) = lenP (p 8) (p 9) → lenP (p 0) (p 6) < lenP (p 0) (p 8) := by
    have H := (quadOrderCyclic p hp 0 6 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3158 : lenP (p 7) (p 9) = lenP (p 8) (p 9) → lenP (p 0) (p 7) < lenP (p 0) (p 8) := by
    have H := (quadOrderCyclic p hp 0 7 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3245 : lenP (p 1) (p 4) = lenP (p 1) (p 5) → lenP (p 2) (p 4) < lenP (p 2) (p 5) := by
    have H := (quadOrderCyclic p hp 1 2 4 5 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3356 : lenP (p 2) (p 7) = lenP (p 2) (p 6) → lenP (p 1) (p 7) < lenP (p 1) (p 6) := by
    have H := (quadOrderCyclic p hp 1 2 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3392 : lenP (p 2) (p 8) = lenP (p 2) (p 7) → lenP (p 1) (p 8) < lenP (p 1) (p 7) := by
    have H := (quadOrderCyclic p hp 1 2 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3536 : lenP (p 3) (p 7) = lenP (p 3) (p 6) → lenP (p 1) (p 7) < lenP (p 1) (p 6) := by
    have H := (quadOrderCyclic p hp 1 3 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3548 : lenP (p 3) (p 8) = lenP (p 3) (p 6) → lenP (p 1) (p 8) < lenP (p 1) (p 6) := by
    have H := (quadOrderCyclic p hp 1 3 6 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3572 : lenP (p 3) (p 8) = lenP (p 3) (p 7) → lenP (p 1) (p 8) < lenP (p 1) (p 7) := by
    have H := (quadOrderCyclic p hp 1 3 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3743 : lenP (p 1) (p 6) = lenP (p 1) (p 5) → lenP (p 6) (p 9) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 1 5 6 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3770 : lenP (p 5) (p 9) = lenP (p 7) (p 9) → lenP (p 1) (p 5) < lenP (p 1) (p 7) := by
    have H := (quadOrderCyclic p hp 1 5 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3865 : lenP (p 3) (p 7) = lenP (p 2) (p 3) → lenP (p 4) (p 7) < lenP (p 2) (p 4) := by
    have H := (quadOrderCyclic p hp 2 3 4 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3889 : lenP (p 3) (p 9) = lenP (p 2) (p 3) → lenP (p 4) (p 9) < lenP (p 2) (p 4) := by
    have H := (quadOrderCyclic p hp 2 3 4 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3992 : lenP (p 3) (p 8) = lenP (p 3) (p 7) → lenP (p 2) (p 8) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 2 3 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4013 : lenP (p 2) (p 8) = lenP (p 2) (p 9) → lenP (p 3) (p 8) < lenP (p 3) (p 9) := by
    have H := (quadOrderCyclic p hp 2 3 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4095 : ¬(lenP (p 2) (p 6) ≤ lenP (p 2) (p 9) ∧ lenP (p 4) (p 9) ≤ lenP (p 4) (p 6)) := by
    have H := (quadOrderCyclic p hp 2 4 6 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4119 : ¬(lenP (p 2) (p 7) ≤ lenP (p 2) (p 9) ∧ lenP (p 4) (p 9) ≤ lenP (p 4) (p 7)) := by
    have H := (quadOrderCyclic p hp 2 4 7 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4124 : lenP (p 4) (p 9) = lenP (p 4) (p 7) → lenP (p 2) (p 9) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 2 4 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4163 : lenP (p 2) (p 6) = lenP (p 2) (p 5) → lenP (p 6) (p 9) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 2 5 6 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H4327 : lenP (p 4) (p 8) = lenP (p 3) (p 8) → lenP (p 4) (p 6) < lenP (p 3) (p 6) := by
    have H := (quadOrderCyclic p hp 3 4 6 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4337 : lenP (p 3) (p 6) = lenP (p 3) (p 9) → lenP (p 4) (p 6) < lenP (p 4) (p 9) := by
    have H := (quadOrderCyclic p hp 3 4 6 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4351 : lenP (p 4) (p 8) = lenP (p 3) (p 8) → lenP (p 4) (p 7) < lenP (p 3) (p 7) := by
    have H := (quadOrderCyclic p hp 3 4 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4373 : lenP (p 3) (p 8) = lenP (p 3) (p 9) → lenP (p 4) (p 8) < lenP (p 4) (p 9) := by
    have H := (quadOrderCyclic p hp 3 4 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4374 : lenP (p 3) (p 8) = lenP (p 4) (p 8) → lenP (p 3) (p 9) < lenP (p 4) (p 9) := by
    have H := (quadOrderCyclic p hp 3 4 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  exact cert
    (lenP (p 0) (p 1))
    (lenP (p 0) (p 2))
    (lenP (p 0) (p 3))
    (lenP (p 0) (p 4))
    (lenP (p 0) (p 5))
    (lenP (p 0) (p 6))
    (lenP (p 0) (p 7))
    (lenP (p 0) (p 8))
    (lenP (p 0) (p 9))
    (lenP (p 1) (p 2))
    (lenP (p 1) (p 3))
    (lenP (p 1) (p 4))
    (lenP (p 1) (p 5))
    (lenP (p 1) (p 6))
    (lenP (p 1) (p 7))
    (lenP (p 1) (p 8))
    (lenP (p 1) (p 9))
    (lenP (p 2) (p 3))
    (lenP (p 2) (p 4))
    (lenP (p 2) (p 5))
    (lenP (p 2) (p 6))
    (lenP (p 2) (p 7))
    (lenP (p 2) (p 8))
    (lenP (p 2) (p 9))
    (lenP (p 3) (p 4))
    (lenP (p 3) (p 5))
    (lenP (p 3) (p 6))
    (lenP (p 3) (p 7))
    (lenP (p 3) (p 8))
    (lenP (p 3) (p 9))
    (lenP (p 4) (p 5))
    (lenP (p 4) (p 6))
    (lenP (p 4) (p 7))
    (lenP (p 4) (p 8))
    (lenP (p 4) (p 9))
    (lenP (p 5) (p 6))
    (lenP (p 5) (p 7))
    (lenP (p 5) (p 8))
    (lenP (p 5) (p 9))
    (lenP (p 6) (p 7))
    (lenP (p 6) (p 8))
    (lenP (p 6) (p 9))
    (lenP (p 7) (p 8))
    (lenP (p 7) (p 9))
    (lenP (p 8) (p 9))
    H0
    H1
    H2
    H3
    H4
    H5
    H6
    H7
    H8
    H9
    H10
    H11
    H12
    H13
    H14
    H15
    H16
    H17
    H18
    H19
    H20
    H22
    H23
    H24
    H25
    H26
    H27
    H28
    H29
    H30
    H31
    H33
    H35
    H37
    H39
    H41
    H42
    H43
    H44
    H45
    H62
    H64
    H66
    H181
    H182
    H253
    H254
    H255
    H258
    H263
    H340
    H342
    H343
    H415
    H445
    H447
    H449
    H488
    H498
    H521
    H563
    H564
    H565
    H566
    H626
    H686
    H1044
    H1123
    H1176
    H1180
    H1185
    H1312
    H1313
    H1316
    H1411
    H1425
    H1447
    H1470
    H1579
    H1610
    H1650
    H1671
    H1690
    H1769
    H1771
    H1773
    H1777
    H1847
    H1853
    H1854
    H1875
    H1876
    H1880
    H1915
    H1937
    H1965
    H1975
    H1987
    H1988
    H2015
    H2028
    H2049
    H2086
    H2093
    H2147
    H2192
    H2204
    H2228
    H2261
    H2264
    H2276
    H2321
    H2393
    H2405
    H2439
    H2513
    H2520
    H2556
    H2585
    H2604
    H2637
    H2642
    H2649
    H2654
    H2657
    H2696
    H2729
    H2784
    H2796
    H2817
    H2822
    H2829
    H2834
    H2843
    H2870
    H2918
    H2963
    H2989
    H3021
    H3023
    H3038
    H3069
    H3098
    H3110
    H3129
    H3131
    H3146
    H3158
    H3245
    H3356
    H3392
    H3536
    H3548
    H3572
    H3743
    H3770
    H3865
    H3889
    H3992
    H4013
    H4095
    H4119
    H4124
    H4163
    H4327
    H4337
    H4351
    H4373
    H4374
#print axioms geometryCase0
end OSP.Decagon
