import DecagonPremises

open Set
namespace OSP.Decagon
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false
def OrderCertificate1 : Prop :=
  ∀ (d01 d02 d03 d04 d05 d06 d07 d08 d09 d12 d13 d14 d15 d16 d17 d18 d19 d23 d24 d25 d26 d27 d28 d29 d34 d35 d36 d37 d38 d39 d45 d46 d47 d48 d49 d56 d57 d58 d59 d67 d68 d69 d78 d79 d89 : ℝ),
    (d01 < d02) →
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
    (d34 < d24) →
    (d56 < d46) →
    (d57 < d47) →
    (d67 < d47) →
    (d56 < d57) →
    (d67 < d57) →
    (d78 < d79) →
    (d89 < d79) →
    (d78 < d07) →
    (d08 < d07) →
    (d79 < d07) →
    (d09 < d07) →
    (d89 < d08) →
    (d09 < d08) →
    (d05 = d01 ∨ d05 = d02 ∨ d05 = d03 ∨ d05 = d04) →
    (d06 = d01 ∨ d06 = d02 ∨ d06 = d03 ∨ d06 = d04) →
    (d07 = d01 ∨ d07 = d02 ∨ d07 = d03 ∨ d07 = d04) →
    (d08 = d01 ∨ d08 = d02 ∨ d08 = d03 ∨ d08 = d04) →
    (d09 = d01 ∨ d09 = d02 ∨ d09 = d03 ∨ d09 = d04) →
    (d01 = d02 ∨ d01 = d03 ∨ d01 = d05 ∨ d01 = d07 ∨ d02 = d03 ∨ d02 = d05 ∨ d02 = d07 ∨ d03 = d05 ∨ d03 = d07 ∨ d05 = d07) →
    (d01 = d02 ∨ d01 = d03 ∨ d01 = d06 ∨ d01 = d07 ∨ d02 = d03 ∨ d02 = d06 ∨ d02 = d07 ∨ d03 = d06 ∨ d03 = d07 ∨ d06 = d07) →
    (d01 = d02 ∨ d01 = d03 ∨ d01 = d07 ∨ d01 = d08 ∨ d02 = d03 ∨ d02 = d07 ∨ d02 = d08 ∨ d03 = d07 ∨ d03 = d08 ∨ d07 = d08) →
    (d01 = d02 ∨ d01 = d04 ∨ d01 = d05 ∨ d01 = d07 ∨ d02 = d04 ∨ d02 = d05 ∨ d02 = d07 ∨ d04 = d05 ∨ d04 = d07 ∨ d05 = d07) →
    (d01 = d02 ∨ d01 = d05 ∨ d01 = d06 ∨ d01 = d07 ∨ d02 = d05 ∨ d02 = d06 ∨ d02 = d07 ∨ d05 = d06 ∨ d05 = d07 ∨ d06 = d07) →
    (d02 = d03 ∨ d02 = d04 ∨ d02 = d08 ∨ d02 = d09 ∨ d03 = d04 ∨ d03 = d08 ∨ d03 = d09 ∨ d04 = d08 ∨ d04 = d09 ∨ d08 = d09) →
    (d03 = d04 ∨ d03 = d06 ∨ d03 = d08 ∨ d03 = d09 ∨ d04 = d06 ∨ d04 = d08 ∨ d04 = d09 ∨ d06 = d08 ∨ d06 = d09 ∨ d08 = d09) →
    (d04 = d05 ∨ d04 = d07 ∨ d04 = d08 ∨ d04 = d09 ∨ d05 = d07 ∨ d05 = d08 ∨ d05 = d09 ∨ d07 = d08 ∨ d07 = d09 ∨ d08 = d09) →
    (d12 = d13 ∨ d12 = d14 ∨ d12 = d15 ∨ d12 = d16 ∨ d13 = d14 ∨ d13 = d15 ∨ d13 = d16 ∨ d14 = d15 ∨ d14 = d16 ∨ d15 = d16) →
    (d12 = d13 ∨ d12 = d14 ∨ d12 = d15 ∨ d12 = d17 ∨ d13 = d14 ∨ d13 = d15 ∨ d13 = d17 ∨ d14 = d15 ∨ d14 = d17 ∨ d15 = d17) →
    (d12 = d13 ∨ d12 = d15 ∨ d12 = d16 ∨ d12 = d17 ∨ d13 = d15 ∨ d13 = d16 ∨ d13 = d17 ∨ d15 = d16 ∨ d15 = d17 ∨ d16 = d17) →
    (d03 = d13 ∨ d03 = d23 ∨ d03 = d37 ∨ d03 = d39 ∨ d13 = d23 ∨ d13 = d37 ∨ d13 = d39 ∨ d23 = d37 ∨ d23 = d39 ∨ d37 = d39) →
    (d04 = d14 ∨ d04 = d24 ∨ d04 = d34 ∨ d04 = d47 ∨ d14 = d24 ∨ d14 = d34 ∨ d14 = d47 ∨ d24 = d34 ∨ d24 = d47 ∨ d34 = d47) →
    (d04 = d14 ∨ d04 = d24 ∨ d04 = d34 ∨ d04 = d48 ∨ d14 = d24 ∨ d14 = d34 ∨ d14 = d48 ∨ d24 = d34 ∨ d24 = d48 ∨ d34 = d48) →
    (d04 = d14 ∨ d04 = d24 ∨ d04 = d34 ∨ d04 = d49 ∨ d14 = d24 ∨ d14 = d34 ∨ d14 = d49 ∨ d24 = d34 ∨ d24 = d49 ∨ d34 = d49) →
    (d05 = d56 ∨ d05 = d57 ∨ d05 = d58 ∨ d05 = d59 ∨ d56 = d57 ∨ d56 = d58 ∨ d56 = d59 ∨ d57 = d58 ∨ d57 = d59 ∨ d58 = d59) →
    (d06 = d16 ∨ d06 = d26 ∨ d06 = d46 ∨ d06 = d56 ∨ d16 = d26 ∨ d16 = d46 ∨ d16 = d56 ∨ d26 = d46 ∨ d26 = d56 ∨ d46 = d56) →
    (d06 = d26 ∨ d06 = d36 ∨ d06 = d46 ∨ d06 = d56 ∨ d26 = d36 ∨ d26 = d46 ∨ d26 = d56 ∨ d36 = d46 ∨ d36 = d56 ∨ d46 = d56) →
    (d06 = d26 ∨ d06 = d46 ∨ d06 = d56 ∨ d06 = d69 ∨ d26 = d46 ∨ d26 = d56 ∨ d26 = d69 ∨ d46 = d56 ∨ d46 = d69 ∨ d56 = d69) →
    (d16 = d26 ∨ d16 = d36 ∨ d16 = d46 ∨ d16 = d56 ∨ d26 = d36 ∨ d26 = d46 ∨ d26 = d56 ∨ d36 = d46 ∨ d36 = d56 ∨ d46 = d56) →
    (d07 = d17 ∨ d07 = d27 ∨ d07 = d57 ∨ d07 = d67 ∨ d17 = d27 ∨ d17 = d57 ∨ d17 = d67 ∨ d27 = d57 ∨ d27 = d67 ∨ d57 = d67) →
    (d07 = d17 ∨ d07 = d37 ∨ d07 = d57 ∨ d07 = d67 ∨ d17 = d37 ∨ d17 = d57 ∨ d17 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67) →
    (d07 = d17 ∨ d07 = d47 ∨ d07 = d57 ∨ d07 = d67 ∨ d17 = d47 ∨ d17 = d57 ∨ d17 = d67 ∨ d47 = d57 ∨ d47 = d67 ∨ d57 = d67) →
    (d07 = d27 ∨ d07 = d37 ∨ d07 = d57 ∨ d07 = d67 ∨ d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67) →
    (d07 = d27 ∨ d07 = d47 ∨ d07 = d57 ∨ d07 = d67 ∨ d27 = d47 ∨ d27 = d57 ∨ d27 = d67 ∨ d47 = d57 ∨ d47 = d67 ∨ d57 = d67) →
    (d07 = d27 ∨ d07 = d57 ∨ d07 = d67 ∨ d07 = d79 ∨ d27 = d57 ∨ d27 = d67 ∨ d27 = d79 ∨ d57 = d67 ∨ d57 = d79 ∨ d67 = d79) →
    (d07 = d27 ∨ d07 = d67 ∨ d07 = d78 ∨ d07 = d79 ∨ d27 = d67 ∨ d27 = d78 ∨ d27 = d79 ∨ d67 = d78 ∨ d67 = d79 ∨ d78 = d79) →
    (d07 = d37 ∨ d07 = d47 ∨ d07 = d57 ∨ d07 = d67 ∨ d37 = d47 ∨ d37 = d57 ∨ d37 = d67 ∨ d47 = d57 ∨ d47 = d67 ∨ d57 = d67) →
    (d07 = d37 ∨ d07 = d47 ∨ d07 = d78 ∨ d07 = d79 ∨ d37 = d47 ∨ d37 = d78 ∨ d37 = d79 ∨ d47 = d78 ∨ d47 = d79 ∨ d78 = d79) →
    (d07 = d37 ∨ d07 = d57 ∨ d07 = d67 ∨ d07 = d78 ∨ d37 = d57 ∨ d37 = d67 ∨ d37 = d78 ∨ d57 = d67 ∨ d57 = d78 ∨ d67 = d78) →
    (d07 = d37 ∨ d07 = d57 ∨ d07 = d67 ∨ d07 = d79 ∨ d37 = d57 ∨ d37 = d67 ∨ d37 = d79 ∨ d57 = d67 ∨ d57 = d79 ∨ d67 = d79) →
    (d07 = d37 ∨ d07 = d57 ∨ d07 = d78 ∨ d07 = d79 ∨ d37 = d57 ∨ d37 = d78 ∨ d37 = d79 ∨ d57 = d78 ∨ d57 = d79 ∨ d78 = d79) →
    (d07 = d37 ∨ d07 = d67 ∨ d07 = d78 ∨ d07 = d79 ∨ d37 = d67 ∨ d37 = d78 ∨ d37 = d79 ∨ d67 = d78 ∨ d67 = d79 ∨ d78 = d79) →
    (d07 = d47 ∨ d07 = d57 ∨ d07 = d67 ∨ d07 = d79 ∨ d47 = d57 ∨ d47 = d67 ∨ d47 = d79 ∨ d57 = d67 ∨ d57 = d79 ∨ d67 = d79) →
    (d07 = d57 ∨ d07 = d67 ∨ d07 = d78 ∨ d07 = d79 ∨ d57 = d67 ∨ d57 = d78 ∨ d57 = d79 ∨ d67 = d78 ∨ d67 = d79 ∨ d78 = d79) →
    (d27 = d37 ∨ d27 = d47 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d57 ∨ d37 = d67 ∨ d47 = d57 ∨ d47 = d67 ∨ d57 = d67) →
    (d37 = d47 ∨ d37 = d57 ∨ d37 = d67 ∨ d37 = d79 ∨ d47 = d57 ∨ d47 = d67 ∨ d47 = d79 ∨ d57 = d67 ∨ d57 = d79 ∨ d67 = d79) →
    (d08 = d18 ∨ d08 = d38 ∨ d08 = d48 ∨ d08 = d89 ∨ d18 = d38 ∨ d18 = d48 ∨ d18 = d89 ∨ d38 = d48 ∨ d38 = d89 ∨ d48 = d89) →
    (d08 = d28 ∨ d08 = d38 ∨ d08 = d48 ∨ d08 = d89 ∨ d28 = d38 ∨ d28 = d48 ∨ d28 = d89 ∨ d38 = d48 ∨ d38 = d89 ∨ d48 = d89) →
    (d08 = d28 ∨ d08 = d38 ∨ d08 = d58 ∨ d08 = d89 ∨ d28 = d38 ∨ d28 = d58 ∨ d28 = d89 ∨ d38 = d58 ∨ d38 = d89 ∨ d58 = d89) →
    (d08 = d28 ∨ d08 = d38 ∨ d08 = d68 ∨ d08 = d78 ∨ d28 = d38 ∨ d28 = d68 ∨ d28 = d78 ∨ d38 = d68 ∨ d38 = d78 ∨ d68 = d78) →
    (d08 = d28 ∨ d08 = d48 ∨ d08 = d58 ∨ d08 = d89 ∨ d28 = d48 ∨ d28 = d58 ∨ d28 = d89 ∨ d48 = d58 ∨ d48 = d89 ∨ d58 = d89) →
    (d08 = d38 ∨ d08 = d48 ∨ d08 = d58 ∨ d08 = d68 ∨ d38 = d48 ∨ d38 = d58 ∨ d38 = d68 ∨ d48 = d58 ∨ d48 = d68 ∨ d58 = d68) →
    (d08 = d38 ∨ d08 = d48 ∨ d08 = d68 ∨ d08 = d89 ∨ d38 = d48 ∨ d38 = d68 ∨ d38 = d89 ∨ d48 = d68 ∨ d48 = d89 ∨ d68 = d89) →
    (d28 = d38 ∨ d28 = d48 ∨ d28 = d58 ∨ d28 = d68 ∨ d38 = d48 ∨ d38 = d58 ∨ d38 = d68 ∨ d48 = d58 ∨ d48 = d68 ∨ d58 = d68) →
    (d28 = d38 ∨ d28 = d48 ∨ d28 = d58 ∨ d28 = d78 ∨ d38 = d48 ∨ d38 = d58 ∨ d38 = d78 ∨ d48 = d58 ∨ d48 = d78 ∨ d58 = d78) →
    (d28 = d38 ∨ d28 = d48 ∨ d28 = d58 ∨ d28 = d89 ∨ d38 = d48 ∨ d38 = d58 ∨ d38 = d89 ∨ d48 = d58 ∨ d48 = d89 ∨ d58 = d89) →
    (d28 = d38 ∨ d28 = d48 ∨ d28 = d68 ∨ d28 = d78 ∨ d38 = d48 ∨ d38 = d68 ∨ d38 = d78 ∨ d48 = d68 ∨ d48 = d78 ∨ d68 = d78) →
    (d28 = d48 ∨ d28 = d58 ∨ d28 = d68 ∨ d28 = d78 ∨ d48 = d58 ∨ d48 = d68 ∨ d48 = d78 ∨ d58 = d68 ∨ d58 = d78 ∨ d68 = d78) →
    (d38 = d48 ∨ d38 = d58 ∨ d38 = d68 ∨ d38 = d78 ∨ d48 = d58 ∨ d48 = d68 ∨ d48 = d78 ∨ d58 = d68 ∨ d58 = d78 ∨ d68 = d78) →
    (d38 = d48 ∨ d38 = d58 ∨ d38 = d68 ∨ d38 = d89 ∨ d48 = d58 ∨ d48 = d68 ∨ d48 = d89 ∨ d58 = d68 ∨ d58 = d89 ∨ d68 = d89) →
    (d38 = d48 ∨ d38 = d58 ∨ d38 = d78 ∨ d38 = d89 ∨ d48 = d58 ∨ d48 = d78 ∨ d48 = d89 ∨ d58 = d78 ∨ d58 = d89 ∨ d78 = d89) →
    (d09 = d29 ∨ d09 = d39 ∨ d09 = d49 ∨ d09 = d59 ∨ d29 = d39 ∨ d29 = d49 ∨ d29 = d59 ∨ d39 = d49 ∨ d39 = d59 ∨ d49 = d59) →
    (d09 = d29 ∨ d09 = d49 ∨ d09 = d59 ∨ d09 = d69 ∨ d29 = d49 ∨ d29 = d59 ∨ d29 = d69 ∨ d49 = d59 ∨ d49 = d69 ∨ d59 = d69) →
    (d09 = d39 ∨ d09 = d49 ∨ d09 = d69 ∨ d09 = d79 ∨ d39 = d49 ∨ d39 = d69 ∨ d39 = d79 ∨ d49 = d69 ∨ d49 = d79 ∨ d69 = d79) →
    (d09 = d49 ∨ d09 = d59 ∨ d09 = d69 ∨ d09 = d79 ∨ d49 = d59 ∨ d49 = d69 ∨ d49 = d79 ∨ d59 = d69 ∨ d59 = d79 ∨ d69 = d79) →
    (d29 = d39 ∨ d29 = d49 ∨ d29 = d59 ∨ d29 = d69 ∨ d39 = d49 ∨ d39 = d59 ∨ d39 = d69 ∨ d49 = d59 ∨ d49 = d69 ∨ d59 = d69) →
    (d29 = d39 ∨ d29 = d49 ∨ d29 = d59 ∨ d29 = d79 ∨ d39 = d49 ∨ d39 = d59 ∨ d39 = d79 ∨ d49 = d59 ∨ d49 = d79 ∨ d59 = d79) →
    (d29 = d39 ∨ d29 = d49 ∨ d29 = d59 ∨ d29 = d89 ∨ d39 = d49 ∨ d39 = d59 ∨ d39 = d89 ∨ d49 = d59 ∨ d49 = d89 ∨ d59 = d89) →
    (d29 = d39 ∨ d29 = d49 ∨ d29 = d69 ∨ d29 = d89 ∨ d39 = d49 ∨ d39 = d69 ∨ d39 = d89 ∨ d49 = d69 ∨ d49 = d89 ∨ d69 = d89) →
    (d29 = d39 ∨ d29 = d49 ∨ d29 = d79 ∨ d29 = d89 ∨ d39 = d49 ∨ d39 = d79 ∨ d39 = d89 ∨ d49 = d79 ∨ d49 = d89 ∨ d79 = d89) →
    (d29 = d49 ∨ d29 = d59 ∨ d29 = d69 ∨ d29 = d79 ∨ d49 = d59 ∨ d49 = d69 ∨ d49 = d79 ∨ d59 = d69 ∨ d59 = d79 ∨ d69 = d79) →
    (d29 = d49 ∨ d29 = d59 ∨ d29 = d69 ∨ d29 = d89 ∨ d49 = d59 ∨ d49 = d69 ∨ d49 = d89 ∨ d59 = d69 ∨ d59 = d89 ∨ d69 = d89) →
    (d39 = d49 ∨ d39 = d59 ∨ d39 = d69 ∨ d39 = d79 ∨ d49 = d59 ∨ d49 = d69 ∨ d49 = d79 ∨ d59 = d69 ∨ d59 = d79 ∨ d69 = d79) →
    (d39 = d49 ∨ d39 = d59 ∨ d39 = d79 ∨ d39 = d89 ∨ d49 = d59 ∨ d49 = d79 ∨ d49 = d89 ∨ d59 = d79 ∨ d59 = d89 ∨ d79 = d89) →
    (d39 = d49 ∨ d39 = d69 ∨ d39 = d79 ∨ d39 = d89 ∨ d49 = d69 ∨ d49 = d79 ∨ d49 = d89 ∨ d69 = d79 ∨ d69 = d89 ∨ d79 = d89) →
    (d49 = d59 ∨ d49 = d69 ∨ d49 = d79 ∨ d49 = d89 ∨ d59 = d69 ∨ d59 = d79 ∨ d59 = d89 ∨ d69 = d79 ∨ d69 = d89 ∨ d79 = d89) →
    (¬(d06 = d16 ∧ d07 = d17)) →
    (¬(d06 = d26 ∧ d07 = d27)) →
    (¬(d07 = d27 ∧ d08 = d28)) →
    (¬(d07 = d37 ∧ d08 = d38)) →
    (¬(d07 = d37 ∧ d09 = d39)) →
    (¬(d07 = d57 ∧ d08 = d58)) →
    (¬(d08 = d58 ∧ d09 = d59)) →
    (¬(d03 = d39 ∧ d04 = d49)) →
    (¬(d16 = d26 ∧ d17 = d27)) →
    (¬(d16 = d36 ∧ d17 = d37)) →
    (¬(d26 = d36 ∧ d27 = d37)) →
    (¬(d27 = d37 ∧ d28 = d38)) →
    (¬(d27 = d37 ∧ d29 = d39)) →
    (¬(d28 = d38 ∧ d29 = d39)) →
    (¬(d26 = d46 ∧ d27 = d47)) →
    (¬(d27 = d47 ∧ d28 = d48)) →
    (¬(d27 = d47 ∧ d29 = d49)) →
    (¬(d28 = d48 ∧ d29 = d49)) →
    (¬(d27 = d57 ∧ d28 = d58)) →
    (¬(d27 = d57 ∧ d29 = d59)) →
    (¬(d28 = d58 ∧ d29 = d59)) →
    (¬(d28 = d68 ∧ d29 = d69)) →
    (¬(d28 = d78 ∧ d29 = d79)) →
    (¬(d02 = d08 ∧ d29 = d89)) →
    (¬(d36 = d46 ∧ d37 = d47)) →
    (¬(d37 = d47 ∧ d38 = d48)) →
    (¬(d37 = d47 ∧ d39 = d49)) →
    (¬(d38 = d48 ∧ d39 = d49)) →
    (¬(d03 = d05 ∧ d13 = d15)) →
    (¬(d38 = d58 ∧ d39 = d59)) →
    (¬(d38 = d68 ∧ d39 = d69)) →
    (¬(d03 = d07 ∧ d38 = d78)) →
    (¬(d03 = d07 ∧ d39 = d79)) →
    (¬(d04 = d05 ∧ d14 = d15)) →
    (¬(d04 = d05 ∧ d49 = d59)) →
    (¬(d04 = d06 ∧ d48 = d68)) →
    (¬(d04 = d06 ∧ d49 = d69)) →
    (¬(d04 = d07 ∧ d14 = d17)) →
    (¬(d58 = d68 ∧ d59 = d69)) →
    (¬(d05 = d07 ∧ d15 = d17)) →
    (¬(d58 = d78 ∧ d59 = d79)) →
    (¬(d05 = d08 ∧ d59 = d89)) →
    (¬(d57 = d79 ∧ d58 = d89)) →
    (¬(d06 = d07 ∧ d69 = d79)) →
    (¬(d68 = d78 ∧ d69 = d79)) →
    (¬(d06 = d08 ∧ d69 = d89)) →
    (¬(d56 = d58 ∧ d69 = d89)) →
    (¬(d67 = d79 ∧ d68 = d89)) →
    (¬(d06 = d09 ∧ d56 = d59)) →
    (d16 = d12 → d06 < d02) →
    (d17 = d12 → d07 < d02) →
    (d03 = d05 → d13 < d15) →
    (d16 = d13 → d06 < d03) →
    (d17 = d13 → d07 < d03) →
    (d04 = d05 → d14 < d15) →
    (d04 = d07 → d14 < d17) →
    (¬(d05 ≤ d06 ∧ d16 ≤ d15)) →
    (d16 = d15 → d06 < d05) →
    (¬(d05 ≤ d07 ∧ d17 ≤ d15)) →
    (d17 = d15 → d07 < d05) →
    (d17 = d16 → d07 < d06) →
    (d18 = d08 → d17 < d07) →
    (¬(d03 ≤ d37 ∧ d27 ≤ d02)) →
    (d04 = d07 → d24 < d27) →
    (d26 = d56 → d02 < d05) →
    (¬(d05 ≤ d02 ∧ d27 ≤ d57)) →
    (d27 = d57 → d02 < d05) →
    (¬(d05 ≤ d02 ∧ d28 ≤ d58)) →
    (d28 = d58 → d02 < d05) →
    (¬(d05 ≤ d02 ∧ d29 ≤ d59)) →
    (d29 = d59 → d02 < d05) →
    (d27 = d67 → d02 < d06) →
    (d06 = d26 → d07 < d27) →
    (¬(d06 ≤ d02 ∧ d28 ≤ d68)) →
    (d28 = d68 → d02 < d06) →
    (d29 = d69 → d02 < d06) →
    (d28 = d08 → d27 < d07) →
    (d07 = d27 → d09 < d29) →
    (d29 = d09 → d28 < d08) →
    (¬(d04 ≤ d47 ∧ d37 ≤ d03)) →
    (d37 = d03 → d47 < d04) →
    (d04 = d49 → d03 < d39) →
    (d37 = d57 → d03 < d05) →
    (¬(d05 ≤ d03 ∧ d38 ≤ d58)) →
    (d38 = d58 → d03 < d05) →
    (¬(d05 ≤ d03 ∧ d39 ≤ d59)) →
    (d39 = d59 → d03 < d05) →
    (¬(d06 ≤ d67 ∧ d37 ≤ d03)) →
    (d37 = d67 → d03 < d06) →
    (d06 = d36 → d07 < d37) →
    (d38 = d68 → d03 < d06) →
    (d39 = d69 → d03 < d06) →
    (d07 = d37 → d08 < d38) →
    (d38 = d08 → d37 < d07) →
    (d07 = d03 → d79 < d39) →
    (¬(d07 ≤ d37 ∧ d39 ≤ d09)) →
    (d39 = d09 → d37 < d07) →
    (¬(d05 ≤ d57 ∧ d47 ≤ d04)) →
    (¬(d05 ≤ d04 ∧ d48 ≤ d58)) →
    (¬(d05 ≤ d58 ∧ d48 ≤ d04)) →
    (d05 = d04 → d58 < d48) →
    (d48 = d04 → d58 < d05) →
    (¬(d05 ≤ d59 ∧ d49 ≤ d04)) →
    (d49 = d04 → d59 < d05) →
    (d49 = d59 → d04 < d05) →
    (d06 = d46 → d07 < d47) →
    (d48 = d68 → d04 < d06) →
    (d49 = d69 → d04 < d06) →
    (d48 = d08 → d47 < d07) →
    (¬(d07 ≤ d04 ∧ d49 ≤ d79)) →
    (d07 = d04 → d79 < d49) →
    (d49 = d09 → d47 < d07) →
    (d06 = d56 → d07 < d57) →
    (d58 = d68 → d05 < d06) →
    (¬(d06 ≤ d69 ∧ d59 ≤ d05)) →
    (d06 = d69 → d05 < d59) →
    (d59 = d69 → d05 < d06) →
    (¬(d07 ≤ d05 ∧ d58 ≤ d78)) →
    (d58 = d78 → d05 < d07) →
    (d07 = d57 → d08 < d58) →
    (¬(d07 ≤ d05 ∧ d59 ≤ d79)) →
    (d59 = d79 → d05 < d07) →
    (d59 = d89 → d05 < d08) →
    (d08 = d58 → d09 < d59) →
    (d07 = d67 → d09 < d69) →
    (d69 = d89 → d06 < d08) →
    (d08 = d68 → d09 < d69) →
    (d16 = d26 → d17 < d27) →
    (d37 = d13 → d47 < d14) →
    (¬(d16 ≤ d36 ∧ d37 ≤ d17)) →
    (d38 = d18 → d37 < d17) →
    (d47 = d14 → d57 < d15) →
    (d16 = d46 → d17 < d47) →
    (d48 = d18 → d47 < d17) →
    (d16 = d56 → d17 < d57) →
    (¬(d16 ≤ d15 ∧ d59 ≤ d69)) →
    (d16 = d15 → d69 < d59) →
    (d17 = d16 → d79 < d69) →
    (d18 = d89 → d17 < d79) →
    (d37 = d23 → d47 < d24) →
    (d39 = d23 → d49 < d24) →
    (d26 = d36 → d27 < d37) →
    (d27 = d37 → d28 < d38) →
    (d38 = d28 → d37 < d27) →
    (d27 = d37 → d29 < d39) →
    (d39 = d29 → d37 < d27) →
    (d28 = d38 → d29 < d39) →
    (d26 = d46 → d27 < d47) →
    (d47 = d27 → d46 < d26) →
    (d27 = d47 → d28 < d48) →
    (d48 = d28 → d47 < d27) →
    (d49 = d29 → d47 < d27) →
    (d49 = d29 → d48 < d28) →
    (d26 = d56 → d27 < d57) →
    (d27 = d57 → d28 < d58) →
    (d27 = d29 → d57 < d59) →
    (d27 = d57 → d29 < d59) →
    (d28 = d58 → d29 < d59) →
    (d69 = d26 → d79 < d27) →
    (d28 = d68 → d29 < d69) →
    (d28 = d89 → d27 < d79) →
    (d28 = d78 → d29 < d79) →
    (d36 = d46 → d37 < d47) →
    (d49 = d39 → d46 < d36) →
    (¬(d37 ≤ d47 ∧ d48 ≤ d38)) →
    (d37 = d47 → d38 < d48) →
    (d48 = d38 → d47 < d37) →
    (¬(d37 ≤ d47 ∧ d49 ≤ d39)) →
    (d37 = d39 → d47 < d49) →
    (d49 = d39 → d47 < d37) →
    (d38 = d48 → d39 < d49) →
    (d49 = d39 → d48 < d38) →
    (d36 = d56 → d38 < d58) →
    (¬(d37 ≤ d57 ∧ d58 ≤ d38)) →
    (¬(d37 ≤ d57 ∧ d59 ≤ d39)) →
    (d37 = d57 → d39 < d59) →
    (¬(d38 ≤ d58 ∧ d59 ≤ d39)) →
    (d38 = d68 → d39 < d69) →
    (d38 = d89 → d37 < d79) →
    (d47 = d79 → d46 < d69) →
    (d48 = d68 → d49 < d69) →
    (d48 = d89 → d47 < d79) →
    (¬(d48 ≤ d78 ∧ d79 ≤ d49)) →
    (d48 = d78 → d49 < d79) →
    (¬(d57 ≤ d58 ∧ d68 ≤ d67)) →
    (¬(d57 ≤ d59 ∧ d69 ≤ d67)) →
    (d58 = d59 → d68 < d69) →
    (d58 = d68 → d59 < d69) →
    (d69 = d59 → d68 < d58) →
    (d58 = d89 → d57 < d79) →
    (d79 = d59 → d78 < d58) →
    (¬(d68 ≤ d78 ∧ d79 ≤ d69)) →
    (d68 = d78 → d69 < d79) →
    (d79 = d69 → d78 < d68) → False

theorem geometryCase1 (cert : OrderCertificate1) (p : Fin 10 → P) (hp : cyclicConvex p)
    (R : ℝ) (ball : ∀ i, q (p i) ≤ R) (h0 : q (p 0)=R) (h4 : q (p 4)=R) (h7 : q (p 7)=R)
    (hull : (0:P) ∈ convexHull ℝ ({p 0,p 4,p 7}:Set P))
    (hs : SmallPins p) : False := by
  obtain ⟨side0,side1,side2⟩ := normalizedSides p hp 7 (Or.inl ⟨by decide,by decide⟩) hull
  have H0 : lenP (p 0) (p 1) < lenP (p 0) (p 2) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1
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
  have H19 : lenP (p 3) (p 4) < lenP (p 2) (p 4) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 0 4 2 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).2
  have H21 : lenP (p 5) (p 6) < lenP (p 4) (p 6) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 7 4 5 6 R h4 h7 (ball 5) side1 (by decide) (by decide) (by decide)).2
  have H23 : lenP (p 5) (p 7) < lenP (p 4) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 7 4 5 7 R h4 h7 (ball 5) side1 (by decide) (by decide) (by decide)).2
  have H25 : lenP (p 6) (p 7) < lenP (p 4) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 7 4 6 7 R h4 h7 (ball 6) side1 (by decide) (by decide) (by decide)).2
  have H26 : lenP (p 5) (p 6) < lenP (p 5) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 7 5 6 7 R h4 h7 (ball 6) side1 (by decide) (by decide) (by decide)).1
  have H27 : lenP (p 6) (p 7) < lenP (p 5) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 4 7 5 6 7 R h4 h7 (ball 6) side1 (by decide) (by decide) (by decide)).2
  have H28 : lenP (p 7) (p 8) < lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 7 0 7 8 9 R h7 h0 (ball 8) side2 (by decide) (by decide) (by decide)).1
  have H29 : lenP (p 8) (p 9) < lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 7 0 7 8 9 R h7 h0 (ball 8) side2 (by decide) (by decide) (by decide)).2
  have H30 : lenP (p 7) (p 8) < lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 7 0 7 8 0 R h7 h0 (ball 8) side2 (by decide) (by decide) (by decide)).1
  have H31 : lenP (p 0) (p 8) < lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 7 0 7 8 0 R h7 h0 (ball 8) side2 (by decide) (by decide) (by decide)).2
  have H32 : lenP (p 7) (p 9) < lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 7 0 7 9 0 R h7 h0 (ball 9) side2 (by decide) (by decide) (by decide)).1
  have H33 : lenP (p 0) (p 9) < lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 7 0 7 9 0 R h7 h0 (ball 9) side2 (by decide) (by decide) (by decide)).2
  have H34 : lenP (p 8) (p 9) < lenP (p 0) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 7 0 8 9 0 R h7 h0 (ball 9) side2 (by decide) (by decide) (by decide)).1
  have H35 : lenP (p 0) (p 9) < lenP (p 0) (p 8) := by
    simpa only [lenPSymm] using (actualCapStrict p hp 7 0 8 9 0 R h7 h0 (ball 9) side2 (by decide) (by decide) (by decide)).2
  have H36 : lenP (p 0) (p 5) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 5 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H37 : lenP (p 0) (p 6) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 6 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H38 : lenP (p 0) (p 7) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 7 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H39 : lenP (p 0) (p 8) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 8 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H40 : lenP (p 0) (p 9) = lenP (p 0) (p 1) ∨ lenP (p 0) (p 9) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 9) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 9) = lenP (p 0) (p 4) := by
    simpa only [lenPSymm] using pinReference hs 0 9 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ((actualCapStrict p hp 0 4 0 1 2 R h0 h4 (ball 1) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 2 3 R h0 h4 (ball 2) side0 (by decide) (by decide) (by decide)).1) ((actualCapStrict p hp 0 4 0 3 4 R h0 h4 (ball 3) side0 (by decide) (by decide) (by decide)).1)
  have H52 : lenP (p 0) (p 1) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using hs 0 1 2 3 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H55 : lenP (p 0) (p 1) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using hs 0 1 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H58 : lenP (p 0) (p 1) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 8) := by
    simpa only [lenPSymm] using hs 0 1 2 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H62 : lenP (p 0) (p 1) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 4) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 4) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using hs 0 1 2 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H71 : lenP (p 0) (p 1) = lenP (p 0) (p 2) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 1) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 7) := by
    simpa only [lenPSymm] using hs 0 1 2 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H125 : lenP (p 0) (p 2) = lenP (p 0) (p 3) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 4) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 2) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 4) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 9) := by
    simpa only [lenPSymm] using hs 0 2 3 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H159 : lenP (p 0) (p 3) = lenP (p 0) (p 4) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 3) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 6) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 6) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 9) := by
    simpa only [lenPSymm] using hs 0 3 4 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H169 : lenP (p 0) (p 4) = lenP (p 0) (p 5) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 4) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 7) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 5) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 0) (p 9) ∨ lenP (p 0) (p 8) = lenP (p 0) (p 9) := by
    simpa only [lenPSymm] using hs 0 4 5 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H242 : lenP (p 1) (p 2) = lenP (p 1) (p 3) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 6) := by
    simpa only [lenPSymm] using hs 1 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H243 : lenP (p 1) (p 2) = lenP (p 1) (p 3) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 4) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 4) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 7) := by
    simpa only [lenPSymm] using hs 1 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H252 : lenP (p 1) (p 2) = lenP (p 1) (p 3) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 2) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 5) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 3) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 6) ∨ lenP (p 1) (p 5) = lenP (p 1) (p 7) ∨ lenP (p 1) (p 6) = lenP (p 1) (p 7) := by
    simpa only [lenPSymm] using hs 1 2 3 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H437 : lenP (p 0) (p 3) = lenP (p 1) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 1) (p 3) = lenP (p 2) (p 3) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 7) ∨ lenP (p 1) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 7) ∨ lenP (p 2) (p 3) = lenP (p 3) (p 9) ∨ lenP (p 3) (p 7) = lenP (p 3) (p 9) := by
    simpa only [lenPSymm] using hs 3 0 1 2 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H552 : lenP (p 0) (p 4) = lenP (p 1) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 7) ∨ lenP (p 1) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 4) (p 7) ∨ lenP (p 2) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 2) (p 4) = lenP (p 4) (p 7) ∨ lenP (p 3) (p 4) = lenP (p 4) (p 7) := by
    simpa only [lenPSymm] using hs 4 0 1 2 3 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H553 : lenP (p 0) (p 4) = lenP (p 1) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 8) ∨ lenP (p 1) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 2) (p 4) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 4) = lenP (p 4) (p 8) := by
    simpa only [lenPSymm] using hs 4 0 1 2 3 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H554 : lenP (p 0) (p 4) = lenP (p 1) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 0) (p 4) = lenP (p 4) (p 9) ∨ lenP (p 1) (p 4) = lenP (p 2) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 1) (p 4) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 4) = lenP (p 3) (p 4) ∨ lenP (p 2) (p 4) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 4) = lenP (p 4) (p 9) := by
    simpa only [lenPSymm] using hs 4 0 1 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H745 : lenP (p 0) (p 5) = lenP (p 5) (p 6) ∨ lenP (p 0) (p 5) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 5) = lenP (p 5) (p 8) ∨ lenP (p 0) (p 5) = lenP (p 5) (p 9) ∨ lenP (p 5) (p 6) = lenP (p 5) (p 7) ∨ lenP (p 5) (p 6) = lenP (p 5) (p 8) ∨ lenP (p 5) (p 6) = lenP (p 5) (p 9) ∨ lenP (p 5) (p 7) = lenP (p 5) (p 8) ∨ lenP (p 5) (p 7) = lenP (p 5) (p 9) ∨ lenP (p 5) (p 8) = lenP (p 5) (p 9) := by
    simpa only [lenPSymm] using hs 5 0 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H807 : lenP (p 0) (p 6) = lenP (p 1) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 2) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 1) (p 6) = lenP (p 2) (p 6) ∨ lenP (p 1) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 1) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 4) (p 6) = lenP (p 5) (p 6) := by
    simpa only [lenPSymm] using hs 6 0 1 2 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H837 : lenP (p 0) (p 6) = lenP (p 2) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 3) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 3) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 3) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 3) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 4) (p 6) = lenP (p 5) (p 6) := by
    simpa only [lenPSymm] using hs 6 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H849 : lenP (p 0) (p 6) = lenP (p 2) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 0) (p 6) = lenP (p 6) (p 9) ∨ lenP (p 2) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 4) (p 6) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 6) = lenP (p 6) (p 9) := by
    simpa only [lenPSymm] using hs 6 0 2 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H872 : lenP (p 1) (p 6) = lenP (p 2) (p 6) ∨ lenP (p 1) (p 6) = lenP (p 3) (p 6) ∨ lenP (p 1) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 1) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 3) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 2) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 3) (p 6) = lenP (p 4) (p 6) ∨ lenP (p 3) (p 6) = lenP (p 5) (p 6) ∨ lenP (p 4) (p 6) = lenP (p 5) (p 6) := by
    simpa only [lenPSymm] using hs 6 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H937 : lenP (p 0) (p 7) = lenP (p 1) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 2) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 2) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) := by
    simpa only [lenPSymm] using hs 7 0 1 2 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H947 : lenP (p 0) (p 7) = lenP (p 1) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) := by
    simpa only [lenPSymm] using hs 7 0 1 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H953 : lenP (p 0) (p 7) = lenP (p 1) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 1) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) := by
    simpa only [lenPSymm] using hs 7 0 1 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H967 : lenP (p 0) (p 7) = lenP (p 2) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) := by
    simpa only [lenPSymm] using hs 7 0 2 3 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H973 : lenP (p 0) (p 7) = lenP (p 2) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) := by
    simpa only [lenPSymm] using hs 7 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H980 : lenP (p 0) (p 7) = lenP (p 2) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 2) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 0 2 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H982 : lenP (p 0) (p 7) = lenP (p 2) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 2) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 2) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 7) (p 8) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 0 2 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H983 : lenP (p 0) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) := by
    simpa only [lenPSymm] using hs 7 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H988 : lenP (p 0) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 7) (p 8) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 0 3 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H989 : lenP (p 0) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 7 0 3 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H990 : lenP (p 0) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 0 3 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H991 : lenP (p 0) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 7) (p 8) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 0 3 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H992 : lenP (p 0) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 7) (p 8) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 0 3 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H994 : lenP (p 0) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 0 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H997 : lenP (p 0) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 0) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 7) (p 8) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 0 5 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1033 : lenP (p 2) (p 7) = lenP (p 3) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 2) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) := by
    simpa only [lenPSymm] using hs 7 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1049 : lenP (p 3) (p 7) = lenP (p 4) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 3) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 7) = lenP (p 5) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 4) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 7) = lenP (p 6) (p 7) ∨ lenP (p 5) (p 7) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 7) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 7 3 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1072 : lenP (p 0) (p 8) = lenP (p 1) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 1) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 1) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 1) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 8) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 8 0 1 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1092 : lenP (p 0) (p 8) = lenP (p 2) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 2) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 8) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 8 0 2 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1095 : lenP (p 0) (p 8) = lenP (p 2) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 2) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 8) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 8 0 2 3 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1096 : lenP (p 0) (p 8) = lenP (p 2) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 0 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1101 : lenP (p 0) (p 8) = lenP (p 2) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 2) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 8) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 8 0 2 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1109 : lenP (p 0) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 6) (p 8) := by
    simpa only [lenPSymm] using hs 8 0 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1113 : lenP (p 0) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 0) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 6) (p 8) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 8 0 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1159 : lenP (p 2) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 6) (p 8) := by
    simpa only [lenPSymm] using hs 8 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1160 : lenP (p 2) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1161 : lenP (p 2) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 8) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 8 2 3 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1162 : lenP (p 2) (p 8) = lenP (p 3) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 2 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1169 : lenP (p 2) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 2) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1174 : lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 6) (p 8) = lenP (p 7) (p 8) := by
    simpa only [lenPSymm] using hs 8 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1175 : lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 8) = lenP (p 6) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 6) (p 8) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 8 3 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1176 : lenP (p 3) (p 8) = lenP (p 4) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 3) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 8) = lenP (p 5) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 4) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 8) = lenP (p 7) (p 8) ∨ lenP (p 5) (p 8) = lenP (p 8) (p 9) ∨ lenP (p 7) (p 8) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 8 3 4 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1215 : lenP (p 0) (p 9) = lenP (p 2) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 3) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) := by
    simpa only [lenPSymm] using hs 9 0 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1225 : lenP (p 0) (p 9) = lenP (p 2) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) := by
    simpa only [lenPSymm] using hs 9 0 2 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1238 : lenP (p 0) (p 9) = lenP (p 3) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 9 0 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1245 : lenP (p 0) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 0) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 9 0 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1285 : lenP (p 2) (p 9) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) := by
    simpa only [lenPSymm] using hs 9 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1286 : lenP (p 2) (p 9) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 9 2 3 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1287 : lenP (p 2) (p 9) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 2 3 4 5 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1289 : lenP (p 2) (p 9) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 2 3 4 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1290 : lenP (p 2) (p 9) = lenP (p 3) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 7) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 2 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1295 : lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 9 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1296 : lenP (p 2) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 2) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 2 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1300 : lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 7) (p 9) := by
    simpa only [lenPSymm] using hs 9 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1302 : lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 7) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 3 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1303 : lenP (p 3) (p 9) = lenP (p 4) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 3) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 7) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 3 4 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1305 : lenP (p 4) (p 9) = lenP (p 5) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 4) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 6) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 5) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 7) (p 9) ∨ lenP (p 6) (p 9) = lenP (p 8) (p 9) ∨ lenP (p 7) (p 9) = lenP (p 8) (p 9) := by
    simpa only [lenPSymm] using hs 9 4 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1328 : ¬(lenP (p 0) (p 6) = lenP (p 1) (p 6) ∧ lenP (p 0) (p 7) = lenP (p 1) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 1 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1349 : ¬(lenP (p 0) (p 6) = lenP (p 2) (p 6) ∧ lenP (p 0) (p 7) = lenP (p 2) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1352 : ¬(lenP (p 0) (p 7) = lenP (p 2) (p 7) ∧ lenP (p 0) (p 8) = lenP (p 2) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 2 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1368 : ¬(lenP (p 0) (p 7) = lenP (p 3) (p 7) ∧ lenP (p 0) (p 8) = lenP (p 3) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1369 : ¬(lenP (p 0) (p 7) = lenP (p 3) (p 7) ∧ lenP (p 0) (p 9) = lenP (p 3) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 3 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1393 : ¬(lenP (p 0) (p 7) = lenP (p 5) (p 7) ∧ lenP (p 0) (p 8) = lenP (p 5) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1395 : ¬(lenP (p 0) (p 8) = lenP (p 5) (p 8) ∧ lenP (p 0) (p 9) = lenP (p 5) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1459 : ¬(lenP (p 0) (p 3) = lenP (p 3) (p 9) ∧ lenP (p 0) (p 4) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 0 9 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1496 : ¬(lenP (p 1) (p 6) = lenP (p 2) (p 6) ∧ lenP (p 1) (p 7) = lenP (p 2) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 1 2 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1517 : ¬(lenP (p 1) (p 6) = lenP (p 3) (p 6) ∧ lenP (p 1) (p 7) = lenP (p 3) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 1 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1636 : ¬(lenP (p 2) (p 6) = lenP (p 3) (p 6) ∧ lenP (p 2) (p 7) = lenP (p 3) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1639 : ¬(lenP (p 2) (p 7) = lenP (p 3) (p 7) ∧ lenP (p 2) (p 8) = lenP (p 3) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1640 : ¬(lenP (p 2) (p 7) = lenP (p 3) (p 7) ∧ lenP (p 2) (p 9) = lenP (p 3) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 3 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1641 : ¬(lenP (p 2) (p 8) = lenP (p 3) (p 8) ∧ lenP (p 2) (p 9) = lenP (p 3) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 3 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1657 : ¬(lenP (p 2) (p 6) = lenP (p 4) (p 6) ∧ lenP (p 2) (p 7) = lenP (p 4) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1660 : ¬(lenP (p 2) (p 7) = lenP (p 4) (p 7) ∧ lenP (p 2) (p 8) = lenP (p 4) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1661 : ¬(lenP (p 2) (p 7) = lenP (p 4) (p 7) ∧ lenP (p 2) (p 9) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1662 : ¬(lenP (p 2) (p 8) = lenP (p 4) (p 8) ∧ lenP (p 2) (p 9) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1676 : ¬(lenP (p 2) (p 7) = lenP (p 5) (p 7) ∧ lenP (p 2) (p 8) = lenP (p 5) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1677 : ¬(lenP (p 2) (p 7) = lenP (p 5) (p 7) ∧ lenP (p 2) (p 9) = lenP (p 5) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1678 : ¬(lenP (p 2) (p 8) = lenP (p 5) (p 8) ∧ lenP (p 2) (p 9) = lenP (p 5) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1691 : ¬(lenP (p 2) (p 8) = lenP (p 6) (p 8) ∧ lenP (p 2) (p 9) = lenP (p 6) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1703 : ¬(lenP (p 2) (p 8) = lenP (p 7) (p 8) ∧ lenP (p 2) (p 9) = lenP (p 7) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1715 : ¬(lenP (p 0) (p 2) = lenP (p 0) (p 8) ∧ lenP (p 2) (p 9) = lenP (p 8) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 2 8 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1755 : ¬(lenP (p 3) (p 6) = lenP (p 4) (p 6) ∧ lenP (p 3) (p 7) = lenP (p 4) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1758 : ¬(lenP (p 3) (p 7) = lenP (p 4) (p 7) ∧ lenP (p 3) (p 8) = lenP (p 4) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1759 : ¬(lenP (p 3) (p 7) = lenP (p 4) (p 7) ∧ lenP (p 3) (p 9) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 4 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1760 : ¬(lenP (p 3) (p 8) = lenP (p 4) (p 8) ∧ lenP (p 3) (p 9) = lenP (p 4) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 4 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1761 : ¬(lenP (p 0) (p 3) = lenP (p 0) (p 5) ∧ lenP (p 1) (p 3) = lenP (p 1) (p 5)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1781 : ¬(lenP (p 3) (p 8) = lenP (p 5) (p 8) ∧ lenP (p 3) (p 9) = lenP (p 5) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 5 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1797 : ¬(lenP (p 3) (p 8) = lenP (p 6) (p 8) ∧ lenP (p 3) (p 9) = lenP (p 6) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1803 : ¬(lenP (p 0) (p 3) = lenP (p 0) (p 7) ∧ lenP (p 3) (p 8) = lenP (p 7) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 7 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1804 : ¬(lenP (p 0) (p 3) = lenP (p 0) (p 7) ∧ lenP (p 3) (p 9) = lenP (p 7) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 3 7 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1836 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 5) ∧ lenP (p 1) (p 4) = lenP (p 1) (p 5)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 5 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1842 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 5) ∧ lenP (p 4) (p 9) = lenP (p 5) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 5 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1868 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 6) ∧ lenP (p 4) (p 8) = lenP (p 6) (p 8)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 6 0 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1869 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 6) ∧ lenP (p 4) (p 9) = lenP (p 6) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 6 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1886 : ¬(lenP (p 0) (p 4) = lenP (p 0) (p 7) ∧ lenP (p 1) (p 4) = lenP (p 1) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 4 7 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1953 : ¬(lenP (p 5) (p 8) = lenP (p 6) (p 8) ∧ lenP (p 5) (p 9) = lenP (p 6) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 6 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1954 : ¬(lenP (p 0) (p 5) = lenP (p 0) (p 7) ∧ lenP (p 1) (p 5) = lenP (p 1) (p 7)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 7 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1974 : ¬(lenP (p 5) (p 8) = lenP (p 7) (p 8) ∧ lenP (p 5) (p 9) = lenP (p 7) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1980 : ¬(lenP (p 0) (p 5) = lenP (p 0) (p 8) ∧ lenP (p 5) (p 9) = lenP (p 8) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 8 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H1993 : ¬(lenP (p 5) (p 7) = lenP (p 7) (p 9) ∧ lenP (p 5) (p 8) = lenP (p 8) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 5 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2010 : ¬(lenP (p 0) (p 6) = lenP (p 0) (p 7) ∧ lenP (p 6) (p 9) = lenP (p 7) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 7 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2031 : ¬(lenP (p 6) (p 8) = lenP (p 7) (p 8) ∧ lenP (p 6) (p 9) = lenP (p 7) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 7 8 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2037 : ¬(lenP (p 0) (p 6) = lenP (p 0) (p 8) ∧ lenP (p 6) (p 9) = lenP (p 8) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 8 0 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2052 : ¬(lenP (p 5) (p 6) = lenP (p 5) (p 8) ∧ lenP (p 6) (p 9) = lenP (p 8) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 8 5 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2053 : ¬(lenP (p 6) (p 7) = lenP (p 7) (p 9) ∧ lenP (p 6) (p 8) = lenP (p 8) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 9 7 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2058 : ¬(lenP (p 0) (p 6) = lenP (p 0) (p 9) ∧ lenP (p 5) (p 6) = lenP (p 5) (p 9)) := by
    simpa only [lenPSymm] using oneWitnessCyclic p hp 6 9 0 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have H2193 : lenP (p 1) (p 6) = lenP (p 1) (p 2) → lenP (p 0) (p 6) < lenP (p 0) (p 2) := by
    have H := (quadOrderCyclic p hp 0 1 2 6 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2205 : lenP (p 1) (p 7) = lenP (p 1) (p 2) → lenP (p 0) (p 7) < lenP (p 0) (p 2) := by
    have H := (quadOrderCyclic p hp 0 1 2 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2250 : lenP (p 0) (p 3) = lenP (p 0) (p 5) → lenP (p 1) (p 3) < lenP (p 1) (p 5) := by
    have H := (quadOrderCyclic p hp 0 1 3 5 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2265 : lenP (p 1) (p 6) = lenP (p 1) (p 3) → lenP (p 0) (p 6) < lenP (p 0) (p 3) := by
    have H := (quadOrderCyclic p hp 0 1 3 6 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2277 : lenP (p 1) (p 7) = lenP (p 1) (p 3) → lenP (p 0) (p 7) < lenP (p 0) (p 3) := by
    have H := (quadOrderCyclic p hp 0 1 3 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2310 : lenP (p 0) (p 4) = lenP (p 0) (p 5) → lenP (p 1) (p 4) < lenP (p 1) (p 5) := by
    have H := (quadOrderCyclic p hp 0 1 4 5 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2334 : lenP (p 0) (p 4) = lenP (p 0) (p 7) → lenP (p 1) (p 4) < lenP (p 1) (p 7) := by
    have H := (quadOrderCyclic p hp 0 1 4 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2368 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 6) ∧ lenP (p 1) (p 6) ≤ lenP (p 1) (p 5)) := by
    have H := (quadOrderCyclic p hp 0 1 5 6 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2373 : lenP (p 1) (p 6) = lenP (p 1) (p 5) → lenP (p 0) (p 6) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 1 5 6 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2380 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 7) ∧ lenP (p 1) (p 7) ≤ lenP (p 1) (p 5)) := by
    have H := (quadOrderCyclic p hp 0 1 5 7 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2385 : lenP (p 1) (p 7) = lenP (p 1) (p 5) → lenP (p 0) (p 7) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 1 5 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2421 : lenP (p 1) (p 7) = lenP (p 1) (p 6) → lenP (p 0) (p 7) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 1 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2456 : lenP (p 1) (p 8) = lenP (p 0) (p 8) → lenP (p 1) (p 7) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 1 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2519 : ¬(lenP (p 0) (p 3) ≤ lenP (p 3) (p 7) ∧ lenP (p 2) (p 7) ≤ lenP (p 0) (p 2)) := by
    have H := (quadOrderCyclic p hp 0 2 3 7 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2586 : lenP (p 0) (p 4) = lenP (p 0) (p 7) → lenP (p 2) (p 4) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 0 2 4 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2619 : lenP (p 2) (p 6) = lenP (p 5) (p 6) → lenP (p 0) (p 2) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 2 5 6 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2626 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 2) ∧ lenP (p 2) (p 7) ≤ lenP (p 5) (p 7)) := by
    have H := (quadOrderCyclic p hp 0 2 5 7 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2631 : lenP (p 2) (p 7) = lenP (p 5) (p 7) → lenP (p 0) (p 2) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 2 5 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2638 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 2) ∧ lenP (p 2) (p 8) ≤ lenP (p 5) (p 8)) := by
    have H := (quadOrderCyclic p hp 0 2 5 8 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2643 : lenP (p 2) (p 8) = lenP (p 5) (p 8) → lenP (p 0) (p 2) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 2 5 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2650 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 2) ∧ lenP (p 2) (p 9) ≤ lenP (p 5) (p 9)) := by
    have H := (quadOrderCyclic p hp 0 2 5 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2655 : lenP (p 2) (p 9) = lenP (p 5) (p 9) → lenP (p 0) (p 2) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 2 5 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2667 : lenP (p 2) (p 7) = lenP (p 6) (p 7) → lenP (p 0) (p 2) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 2 6 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2671 : lenP (p 0) (p 6) = lenP (p 2) (p 6) → lenP (p 0) (p 7) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 0 2 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2674 : ¬(lenP (p 0) (p 6) ≤ lenP (p 0) (p 2) ∧ lenP (p 2) (p 8) ≤ lenP (p 6) (p 8)) := by
    have H := (quadOrderCyclic p hp 0 2 6 8 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2679 : lenP (p 2) (p 8) = lenP (p 6) (p 8) → lenP (p 0) (p 2) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 2 6 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2691 : lenP (p 2) (p 9) = lenP (p 6) (p 9) → lenP (p 0) (p 2) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 2 6 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2708 : lenP (p 2) (p 8) = lenP (p 0) (p 8) → lenP (p 2) (p 7) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 2 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2719 : lenP (p 0) (p 7) = lenP (p 2) (p 7) → lenP (p 0) (p 9) < lenP (p 2) (p 9) := by
    have H := (quadOrderCyclic p hp 0 2 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2732 : lenP (p 2) (p 9) = lenP (p 0) (p 9) → lenP (p 2) (p 8) < lenP (p 0) (p 8) := by
    have H := (quadOrderCyclic p hp 0 2 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2759 : ¬(lenP (p 0) (p 4) ≤ lenP (p 4) (p 7) ∧ lenP (p 3) (p 7) ≤ lenP (p 0) (p 3)) := by
    have H := (quadOrderCyclic p hp 0 3 4 7 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2762 : lenP (p 3) (p 7) = lenP (p 0) (p 3) → lenP (p 4) (p 7) < lenP (p 0) (p 4) := by
    have H := (quadOrderCyclic p hp 0 3 4 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2785 : lenP (p 0) (p 4) = lenP (p 4) (p 9) → lenP (p 0) (p 3) < lenP (p 3) (p 9) := by
    have H := (quadOrderCyclic p hp 0 3 4 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2811 : lenP (p 3) (p 7) = lenP (p 5) (p 7) → lenP (p 0) (p 3) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 3 5 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2818 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 3) ∧ lenP (p 3) (p 8) ≤ lenP (p 5) (p 8)) := by
    have H := (quadOrderCyclic p hp 0 3 5 8 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2823 : lenP (p 3) (p 8) = lenP (p 5) (p 8) → lenP (p 0) (p 3) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 3 5 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2830 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 3) ∧ lenP (p 3) (p 9) ≤ lenP (p 5) (p 9)) := by
    have H := (quadOrderCyclic p hp 0 3 5 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2835 : lenP (p 3) (p 9) = lenP (p 5) (p 9) → lenP (p 0) (p 3) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 3 5 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2843 : ¬(lenP (p 0) (p 6) ≤ lenP (p 6) (p 7) ∧ lenP (p 3) (p 7) ≤ lenP (p 0) (p 3)) := by
    have H := (quadOrderCyclic p hp 0 3 6 7 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2847 : lenP (p 3) (p 7) = lenP (p 6) (p 7) → lenP (p 0) (p 3) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 3 6 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2851 : lenP (p 0) (p 6) = lenP (p 3) (p 6) → lenP (p 0) (p 7) < lenP (p 3) (p 7) := by
    have H := (quadOrderCyclic p hp 0 3 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2859 : lenP (p 3) (p 8) = lenP (p 6) (p 8) → lenP (p 0) (p 3) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 3 6 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2871 : lenP (p 3) (p 9) = lenP (p 6) (p 9) → lenP (p 0) (p 3) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 3 6 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2887 : lenP (p 0) (p 7) = lenP (p 3) (p 7) → lenP (p 0) (p 8) < lenP (p 3) (p 8) := by
    have H := (quadOrderCyclic p hp 0 3 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2888 : lenP (p 3) (p 8) = lenP (p 0) (p 8) → lenP (p 3) (p 7) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 3 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2892 : lenP (p 0) (p 7) = lenP (p 0) (p 3) → lenP (p 7) (p 9) < lenP (p 3) (p 9) := by
    have H := (quadOrderCyclic p hp 0 3 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2897 : ¬(lenP (p 0) (p 7) ≤ lenP (p 3) (p 7) ∧ lenP (p 3) (p 9) ≤ lenP (p 0) (p 9)) := by
    have H := (quadOrderCyclic p hp 0 3 7 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2900 : lenP (p 3) (p 9) = lenP (p 0) (p 9) → lenP (p 3) (p 7) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 3 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2927 : ¬(lenP (p 0) (p 5) ≤ lenP (p 5) (p 7) ∧ lenP (p 4) (p 7) ≤ lenP (p 0) (p 4)) := by
    have H := (quadOrderCyclic p hp 0 4 5 7 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2938 : ¬(lenP (p 0) (p 5) ≤ lenP (p 0) (p 4) ∧ lenP (p 4) (p 8) ≤ lenP (p 5) (p 8)) := by
    have H := (quadOrderCyclic p hp 0 4 5 8 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2939 : ¬(lenP (p 0) (p 5) ≤ lenP (p 5) (p 8) ∧ lenP (p 4) (p 8) ≤ lenP (p 0) (p 4)) := by
    have H := (quadOrderCyclic p hp 0 4 5 8 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2940 : lenP (p 0) (p 5) = lenP (p 0) (p 4) → lenP (p 5) (p 8) < lenP (p 4) (p 8) := by
    have H := (quadOrderCyclic p hp 0 4 5 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2942 : lenP (p 4) (p 8) = lenP (p 0) (p 4) → lenP (p 5) (p 8) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 4 5 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2951 : ¬(lenP (p 0) (p 5) ≤ lenP (p 5) (p 9) ∧ lenP (p 4) (p 9) ≤ lenP (p 0) (p 4)) := by
    have H := (quadOrderCyclic p hp 0 4 5 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H2954 : lenP (p 4) (p 9) = lenP (p 0) (p 4) → lenP (p 5) (p 9) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 4 5 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2955 : lenP (p 4) (p 9) = lenP (p 5) (p 9) → lenP (p 0) (p 4) < lenP (p 0) (p 5) := by
    have H := (quadOrderCyclic p hp 0 4 5 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2971 : lenP (p 0) (p 6) = lenP (p 4) (p 6) → lenP (p 0) (p 7) < lenP (p 4) (p 7) := by
    have H := (quadOrderCyclic p hp 0 4 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H2979 : lenP (p 4) (p 8) = lenP (p 6) (p 8) → lenP (p 0) (p 4) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 4 6 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H2991 : lenP (p 4) (p 9) = lenP (p 6) (p 9) → lenP (p 0) (p 4) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 4 6 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3008 : lenP (p 4) (p 8) = lenP (p 0) (p 8) → lenP (p 4) (p 7) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 4 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3010 : ¬(lenP (p 0) (p 7) ≤ lenP (p 0) (p 4) ∧ lenP (p 4) (p 9) ≤ lenP (p 7) (p 9)) := by
    have H := (quadOrderCyclic p hp 0 4 7 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3012 : lenP (p 0) (p 7) = lenP (p 0) (p 4) → lenP (p 7) (p 9) < lenP (p 4) (p 9) := by
    have H := (quadOrderCyclic p hp 0 4 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3020 : lenP (p 4) (p 9) = lenP (p 0) (p 9) → lenP (p 4) (p 7) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 4 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3043 : lenP (p 0) (p 6) = lenP (p 5) (p 6) → lenP (p 0) (p 7) < lenP (p 5) (p 7) := by
    have H := (quadOrderCyclic p hp 0 5 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3051 : lenP (p 5) (p 8) = lenP (p 6) (p 8) → lenP (p 0) (p 5) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 5 6 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3059 : ¬(lenP (p 0) (p 6) ≤ lenP (p 6) (p 9) ∧ lenP (p 5) (p 9) ≤ lenP (p 0) (p 5)) := by
    have H := (quadOrderCyclic p hp 0 5 6 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3061 : lenP (p 0) (p 6) = lenP (p 6) (p 9) → lenP (p 0) (p 5) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 0 5 6 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3063 : lenP (p 5) (p 9) = lenP (p 6) (p 9) → lenP (p 0) (p 5) < lenP (p 0) (p 6) := by
    have H := (quadOrderCyclic p hp 0 5 6 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3070 : ¬(lenP (p 0) (p 7) ≤ lenP (p 0) (p 5) ∧ lenP (p 5) (p 8) ≤ lenP (p 7) (p 8)) := by
    have H := (quadOrderCyclic p hp 0 5 7 8 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3075 : lenP (p 5) (p 8) = lenP (p 7) (p 8) → lenP (p 0) (p 5) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 5 7 8 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3079 : lenP (p 0) (p 7) = lenP (p 5) (p 7) → lenP (p 0) (p 8) < lenP (p 5) (p 8) := by
    have H := (quadOrderCyclic p hp 0 5 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3082 : ¬(lenP (p 0) (p 7) ≤ lenP (p 0) (p 5) ∧ lenP (p 5) (p 9) ≤ lenP (p 7) (p 9)) := by
    have H := (quadOrderCyclic p hp 0 5 7 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3087 : lenP (p 5) (p 9) = lenP (p 7) (p 9) → lenP (p 0) (p 5) < lenP (p 0) (p 7) := by
    have H := (quadOrderCyclic p hp 0 5 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3099 : lenP (p 5) (p 9) = lenP (p 8) (p 9) → lenP (p 0) (p 5) < lenP (p 0) (p 8) := by
    have H := (quadOrderCyclic p hp 0 5 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3103 : lenP (p 0) (p 8) = lenP (p 5) (p 8) → lenP (p 0) (p 9) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 0 5 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3127 : lenP (p 0) (p 7) = lenP (p 6) (p 7) → lenP (p 0) (p 9) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 0 6 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3135 : lenP (p 6) (p 9) = lenP (p 8) (p 9) → lenP (p 0) (p 6) < lenP (p 0) (p 8) := by
    have H := (quadOrderCyclic p hp 0 6 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3139 : lenP (p 0) (p 8) = lenP (p 6) (p 8) → lenP (p 0) (p 9) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 0 6 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3343 : lenP (p 1) (p 6) = lenP (p 2) (p 6) → lenP (p 1) (p 7) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 1 2 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3434 : lenP (p 3) (p 7) = lenP (p 1) (p 3) → lenP (p 4) (p 7) < lenP (p 1) (p 4) := by
    have H := (quadOrderCyclic p hp 1 3 4 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3521 : ¬(lenP (p 1) (p 6) ≤ lenP (p 3) (p 6) ∧ lenP (p 3) (p 7) ≤ lenP (p 1) (p 7)) := by
    have H := (quadOrderCyclic p hp 1 3 6 7 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3560 : lenP (p 3) (p 8) = lenP (p 1) (p 8) → lenP (p 3) (p 7) < lenP (p 1) (p 7) := by
    have H := (quadOrderCyclic p hp 1 3 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3602 : lenP (p 4) (p 7) = lenP (p 1) (p 4) → lenP (p 5) (p 7) < lenP (p 1) (p 5) := by
    have H := (quadOrderCyclic p hp 1 4 5 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3643 : lenP (p 1) (p 6) = lenP (p 4) (p 6) → lenP (p 1) (p 7) < lenP (p 4) (p 7) := by
    have H := (quadOrderCyclic p hp 1 4 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3680 : lenP (p 4) (p 8) = lenP (p 1) (p 8) → lenP (p 4) (p 7) < lenP (p 1) (p 7) := by
    have H := (quadOrderCyclic p hp 1 4 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3715 : lenP (p 1) (p 6) = lenP (p 5) (p 6) → lenP (p 1) (p 7) < lenP (p 5) (p 7) := by
    have H := (quadOrderCyclic p hp 1 5 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3730 : ¬(lenP (p 1) (p 6) ≤ lenP (p 1) (p 5) ∧ lenP (p 5) (p 9) ≤ lenP (p 6) (p 9)) := by
    have H := (quadOrderCyclic p hp 1 5 6 9 (by decide) (by decide) (by decide)).1
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H3732 : lenP (p 1) (p 6) = lenP (p 1) (p 5) → lenP (p 6) (p 9) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 1 5 6 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3792 : lenP (p 1) (p 7) = lenP (p 1) (p 6) → lenP (p 7) (p 9) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 1 6 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3817 : lenP (p 1) (p 8) = lenP (p 8) (p 9) → lenP (p 1) (p 7) < lenP (p 7) (p 9) := by
    have H := (quadOrderCyclic p hp 1 7 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3854 : lenP (p 3) (p 7) = lenP (p 2) (p 3) → lenP (p 4) (p 7) < lenP (p 2) (p 4) := by
    have H := (quadOrderCyclic p hp 2 3 4 7 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3878 : lenP (p 3) (p 9) = lenP (p 2) (p 3) → lenP (p 4) (p 9) < lenP (p 2) (p 4) := by
    have H := (quadOrderCyclic p hp 2 3 4 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H3943 : lenP (p 2) (p 6) = lenP (p 3) (p 6) → lenP (p 2) (p 7) < lenP (p 3) (p 7) := by
    have H := (quadOrderCyclic p hp 2 3 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3979 : lenP (p 2) (p 7) = lenP (p 3) (p 7) → lenP (p 2) (p 8) < lenP (p 3) (p 8) := by
    have H := (quadOrderCyclic p hp 2 3 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3980 : lenP (p 3) (p 8) = lenP (p 2) (p 8) → lenP (p 3) (p 7) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 2 3 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3991 : lenP (p 2) (p 7) = lenP (p 3) (p 7) → lenP (p 2) (p 9) < lenP (p 3) (p 9) := by
    have H := (quadOrderCyclic p hp 2 3 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H3992 : lenP (p 3) (p 9) = lenP (p 2) (p 9) → lenP (p 3) (p 7) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 2 3 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4003 : lenP (p 2) (p 8) = lenP (p 3) (p 8) → lenP (p 2) (p 9) < lenP (p 3) (p 9) := by
    have H := (quadOrderCyclic p hp 2 3 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4063 : lenP (p 2) (p 6) = lenP (p 4) (p 6) → lenP (p 2) (p 7) < lenP (p 4) (p 7) := by
    have H := (quadOrderCyclic p hp 2 4 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4064 : lenP (p 4) (p 7) = lenP (p 2) (p 7) → lenP (p 4) (p 6) < lenP (p 2) (p 6) := by
    have H := (quadOrderCyclic p hp 2 4 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4099 : lenP (p 2) (p 7) = lenP (p 4) (p 7) → lenP (p 2) (p 8) < lenP (p 4) (p 8) := by
    have H := (quadOrderCyclic p hp 2 4 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4100 : lenP (p 4) (p 8) = lenP (p 2) (p 8) → lenP (p 4) (p 7) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 2 4 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4112 : lenP (p 4) (p 9) = lenP (p 2) (p 9) → lenP (p 4) (p 7) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 2 4 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4124 : lenP (p 4) (p 9) = lenP (p 2) (p 9) → lenP (p 4) (p 8) < lenP (p 2) (p 8) := by
    have H := (quadOrderCyclic p hp 2 4 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4135 : lenP (p 2) (p 6) = lenP (p 5) (p 6) → lenP (p 2) (p 7) < lenP (p 5) (p 7) := by
    have H := (quadOrderCyclic p hp 2 5 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4171 : lenP (p 2) (p 7) = lenP (p 5) (p 7) → lenP (p 2) (p 8) < lenP (p 5) (p 8) := by
    have H := (quadOrderCyclic p hp 2 5 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4182 : lenP (p 2) (p 7) = lenP (p 2) (p 9) → lenP (p 5) (p 7) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 2 5 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4183 : lenP (p 2) (p 7) = lenP (p 5) (p 7) → lenP (p 2) (p 9) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 2 5 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4195 : lenP (p 2) (p 8) = lenP (p 5) (p 8) → lenP (p 2) (p 9) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 2 5 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4214 : lenP (p 6) (p 9) = lenP (p 2) (p 6) → lenP (p 7) (p 9) < lenP (p 2) (p 7) := by
    have H := (quadOrderCyclic p hp 2 6 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H4231 : lenP (p 2) (p 8) = lenP (p 6) (p 8) → lenP (p 2) (p 9) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 2 6 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4237 : lenP (p 2) (p 8) = lenP (p 8) (p 9) → lenP (p 2) (p 7) < lenP (p 7) (p 9) := by
    have H := (quadOrderCyclic p hp 2 7 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H4243 : lenP (p 2) (p 8) = lenP (p 7) (p 8) → lenP (p 2) (p 9) < lenP (p 7) (p 9) := by
    have H := (quadOrderCyclic p hp 2 7 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4303 : lenP (p 3) (p 6) = lenP (p 4) (p 6) → lenP (p 3) (p 7) < lenP (p 4) (p 7) := by
    have H := (quadOrderCyclic p hp 3 4 6 7 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4328 : lenP (p 4) (p 9) = lenP (p 3) (p 9) → lenP (p 4) (p 6) < lenP (p 3) (p 6) := by
    have H := (quadOrderCyclic p hp 3 4 6 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4337 : ¬(lenP (p 3) (p 7) ≤ lenP (p 4) (p 7) ∧ lenP (p 4) (p 8) ≤ lenP (p 3) (p 8)) := by
    have H := (quadOrderCyclic p hp 3 4 7 8 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4339 : lenP (p 3) (p 7) = lenP (p 4) (p 7) → lenP (p 3) (p 8) < lenP (p 4) (p 8) := by
    have H := (quadOrderCyclic p hp 3 4 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4340 : lenP (p 4) (p 8) = lenP (p 3) (p 8) → lenP (p 4) (p 7) < lenP (p 3) (p 7) := by
    have H := (quadOrderCyclic p hp 3 4 7 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4349 : ¬(lenP (p 3) (p 7) ≤ lenP (p 4) (p 7) ∧ lenP (p 4) (p 9) ≤ lenP (p 3) (p 9)) := by
    have H := (quadOrderCyclic p hp 3 4 7 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4350 : lenP (p 3) (p 7) = lenP (p 3) (p 9) → lenP (p 4) (p 7) < lenP (p 4) (p 9) := by
    have H := (quadOrderCyclic p hp 3 4 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4352 : lenP (p 4) (p 9) = lenP (p 3) (p 9) → lenP (p 4) (p 7) < lenP (p 3) (p 7) := by
    have H := (quadOrderCyclic p hp 3 4 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4363 : lenP (p 3) (p 8) = lenP (p 4) (p 8) → lenP (p 3) (p 9) < lenP (p 4) (p 9) := by
    have H := (quadOrderCyclic p hp 3 4 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4364 : lenP (p 4) (p 9) = lenP (p 3) (p 9) → lenP (p 4) (p 8) < lenP (p 3) (p 8) := by
    have H := (quadOrderCyclic p hp 3 4 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4387 : lenP (p 3) (p 6) = lenP (p 5) (p 6) → lenP (p 3) (p 8) < lenP (p 5) (p 8) := by
    have H := (quadOrderCyclic p hp 3 5 6 8 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4409 : ¬(lenP (p 3) (p 7) ≤ lenP (p 5) (p 7) ∧ lenP (p 5) (p 8) ≤ lenP (p 3) (p 8)) := by
    have H := (quadOrderCyclic p hp 3 5 7 8 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4421 : ¬(lenP (p 3) (p 7) ≤ lenP (p 5) (p 7) ∧ lenP (p 5) (p 9) ≤ lenP (p 3) (p 9)) := by
    have H := (quadOrderCyclic p hp 3 5 7 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4423 : lenP (p 3) (p 7) = lenP (p 5) (p 7) → lenP (p 3) (p 9) < lenP (p 5) (p 9) := by
    have H := (quadOrderCyclic p hp 3 5 7 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4433 : ¬(lenP (p 3) (p 8) ≤ lenP (p 5) (p 8) ∧ lenP (p 5) (p 9) ≤ lenP (p 3) (p 9)) := by
    have H := (quadOrderCyclic p hp 3 5 8 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4471 : lenP (p 3) (p 8) = lenP (p 6) (p 8) → lenP (p 3) (p 9) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 3 6 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4477 : lenP (p 3) (p 8) = lenP (p 8) (p 9) → lenP (p 3) (p 7) < lenP (p 7) (p 9) := by
    have H := (quadOrderCyclic p hp 3 7 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H4573 : lenP (p 4) (p 7) = lenP (p 7) (p 9) → lenP (p 4) (p 6) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 4 6 7 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H4591 : lenP (p 4) (p 8) = lenP (p 6) (p 8) → lenP (p 4) (p 9) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 4 6 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4597 : lenP (p 4) (p 8) = lenP (p 8) (p 9) → lenP (p 4) (p 7) < lenP (p 7) (p 9) := by
    have H := (quadOrderCyclic p hp 4 7 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H4601 : ¬(lenP (p 4) (p 8) ≤ lenP (p 7) (p 8) ∧ lenP (p 7) (p 9) ≤ lenP (p 4) (p 9)) := by
    have H := (quadOrderCyclic p hp 4 7 8 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4603 : lenP (p 4) (p 8) = lenP (p 7) (p 8) → lenP (p 4) (p 9) < lenP (p 7) (p 9) := by
    have H := (quadOrderCyclic p hp 4 7 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4612 : ¬(lenP (p 5) (p 7) ≤ lenP (p 5) (p 8) ∧ lenP (p 6) (p 8) ≤ lenP (p 6) (p 7)) := by
    have H := (quadOrderCyclic p hp 5 6 7 8 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4624 : ¬(lenP (p 5) (p 7) ≤ lenP (p 5) (p 9) ∧ lenP (p 6) (p 9) ≤ lenP (p 6) (p 7)) := by
    have H := (quadOrderCyclic p hp 5 6 7 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4638 : lenP (p 5) (p 8) = lenP (p 5) (p 9) → lenP (p 6) (p 8) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 5 6 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4639 : lenP (p 5) (p 8) = lenP (p 6) (p 8) → lenP (p 5) (p 9) < lenP (p 6) (p 9) := by
    have H := (quadOrderCyclic p hp 5 6 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4640 : lenP (p 6) (p 9) = lenP (p 5) (p 9) → lenP (p 6) (p 8) < lenP (p 5) (p 8) := by
    have H := (quadOrderCyclic p hp 5 6 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4645 : lenP (p 5) (p 8) = lenP (p 8) (p 9) → lenP (p 5) (p 7) < lenP (p 7) (p 9) := by
    have H := (quadOrderCyclic p hp 5 7 8 9 (by decide) (by decide) (by decide)).1
    intro h
    linarith only [H,h]
  have H4652 : lenP (p 7) (p 9) = lenP (p 5) (p 9) → lenP (p 7) (p 8) < lenP (p 5) (p 8) := by
    have H := (quadOrderCyclic p hp 5 7 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4661 : ¬(lenP (p 6) (p 8) ≤ lenP (p 7) (p 8) ∧ lenP (p 7) (p 9) ≤ lenP (p 6) (p 9)) := by
    have H := (quadOrderCyclic p hp 6 7 8 9 (by decide) (by decide) (by decide)).2
    intro h
    obtain ⟨h₁,h₂⟩ := h; linarith only [H,h₁,h₂]
  have H4663 : lenP (p 6) (p 8) = lenP (p 7) (p 8) → lenP (p 6) (p 9) < lenP (p 7) (p 9) := by
    have H := (quadOrderCyclic p hp 6 7 8 9 (by decide) (by decide) (by decide)).2
    intro h
    linarith only [H,h]
  have H4664 : lenP (p 7) (p 9) = lenP (p 6) (p 9) → lenP (p 7) (p 8) < lenP (p 6) (p 8) := by
    have H := (quadOrderCyclic p hp 6 7 8 9 (by decide) (by decide) (by decide)).2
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
    H19
    H21
    H23
    H25
    H26
    H27
    H28
    H29
    H30
    H31
    H32
    H33
    H34
    H35
    H36
    H37
    H38
    H39
    H40
    H52
    H55
    H58
    H62
    H71
    H125
    H159
    H169
    H242
    H243
    H252
    H437
    H552
    H553
    H554
    H745
    H807
    H837
    H849
    H872
    H937
    H947
    H953
    H967
    H973
    H980
    H982
    H983
    H988
    H989
    H990
    H991
    H992
    H994
    H997
    H1033
    H1049
    H1072
    H1092
    H1095
    H1096
    H1101
    H1109
    H1113
    H1159
    H1160
    H1161
    H1162
    H1169
    H1174
    H1175
    H1176
    H1215
    H1225
    H1238
    H1245
    H1285
    H1286
    H1287
    H1289
    H1290
    H1295
    H1296
    H1300
    H1302
    H1303
    H1305
    H1328
    H1349
    H1352
    H1368
    H1369
    H1393
    H1395
    H1459
    H1496
    H1517
    H1636
    H1639
    H1640
    H1641
    H1657
    H1660
    H1661
    H1662
    H1676
    H1677
    H1678
    H1691
    H1703
    H1715
    H1755
    H1758
    H1759
    H1760
    H1761
    H1781
    H1797
    H1803
    H1804
    H1836
    H1842
    H1868
    H1869
    H1886
    H1953
    H1954
    H1974
    H1980
    H1993
    H2010
    H2031
    H2037
    H2052
    H2053
    H2058
    H2193
    H2205
    H2250
    H2265
    H2277
    H2310
    H2334
    H2368
    H2373
    H2380
    H2385
    H2421
    H2456
    H2519
    H2586
    H2619
    H2626
    H2631
    H2638
    H2643
    H2650
    H2655
    H2667
    H2671
    H2674
    H2679
    H2691
    H2708
    H2719
    H2732
    H2759
    H2762
    H2785
    H2811
    H2818
    H2823
    H2830
    H2835
    H2843
    H2847
    H2851
    H2859
    H2871
    H2887
    H2888
    H2892
    H2897
    H2900
    H2927
    H2938
    H2939
    H2940
    H2942
    H2951
    H2954
    H2955
    H2971
    H2979
    H2991
    H3008
    H3010
    H3012
    H3020
    H3043
    H3051
    H3059
    H3061
    H3063
    H3070
    H3075
    H3079
    H3082
    H3087
    H3099
    H3103
    H3127
    H3135
    H3139
    H3343
    H3434
    H3521
    H3560
    H3602
    H3643
    H3680
    H3715
    H3730
    H3732
    H3792
    H3817
    H3854
    H3878
    H3943
    H3979
    H3980
    H3991
    H3992
    H4003
    H4063
    H4064
    H4099
    H4100
    H4112
    H4124
    H4135
    H4171
    H4182
    H4183
    H4195
    H4214
    H4231
    H4237
    H4243
    H4303
    H4328
    H4337
    H4339
    H4340
    H4349
    H4350
    H4352
    H4363
    H4364
    H4387
    H4409
    H4421
    H4423
    H4433
    H4471
    H4477
    H4573
    H4591
    H4597
    H4601
    H4603
    H4612
    H4624
    H4638
    H4639
    H4640
    H4645
    H4652
    H4661
    H4663
    H4664
#print axioms geometryCase1
end OSP.Decagon
