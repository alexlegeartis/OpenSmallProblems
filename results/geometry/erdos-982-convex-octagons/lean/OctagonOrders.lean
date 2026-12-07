import Mathlib.Tactic.Tauto
import Mathlib.Order.Basic
namespace OSP.Octagon
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
private theorem proofC1 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h0 : d01 < d02) : ¬(d02 ≤ d01) := by
  classical
  exact (show (d01 < d02) → (¬(d02 ≤ d01)) from by
    try simp only [not_le, eq_comm]
    tauto) h0
private theorem proofC2 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h2 : d01 < d03) : ¬(d03 ≤ d01) := by
  classical
  exact (show (d01 < d03) → (¬(d03 ≤ d01)) from by
    try simp only [not_le, eq_comm]
    tauto) h2
private theorem proofC4 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h4 : d02 < d03) : ¬(d03 ≤ d02) := by
  classical
  exact (show (d02 < d03) → (¬(d03 ≤ d02)) from by
    try simp only [not_le, eq_comm]
    tauto) h4
private theorem proofC6 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h11 : d46 < d36) : ¬(d36 ≤ d46) := by
  classical
  exact (show (d46 < d36) → (¬(d36 ≤ d46)) from by
    try simp only [not_le, eq_comm]
    tauto) h11
private theorem proofC7 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h13 : d56 < d36) : ¬(d36 ≤ d56) := by
  classical
  exact (show (d56 < d36) → (¬(d36 ≤ d56)) from by
    try simp only [not_le, eq_comm]
    tauto) h13
private theorem proofC8 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h15 : d56 < d46) : ¬(d46 ≤ d56) := by
  classical
  exact (show (d56 < d46) → (¬(d46 ≤ d56)) from by
    try simp only [not_le, eq_comm]
    tauto) h15
private theorem proofC10 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h18 : d04 = d01 ∨ d04 = d02 ∨ d04 = d03) : d01 = d04 ∨ d02 = d04 ∨ d03 = d04 := by
  classical
  exact (show (d04 = d01 ∨ d04 = d02 ∨ d04 = d03) → (d01 = d04 ∨ d02 = d04 ∨ d03 = d04) from by
    try simp only [not_le, eq_comm]
    tauto) h18
private theorem proofC11 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h19 : d05 = d01 ∨ d05 = d02 ∨ d05 = d03) : d01 = d05 ∨ d02 = d05 ∨ d03 = d05 := by
  classical
  exact (show (d05 = d01 ∨ d05 = d02 ∨ d05 = d03) → (d01 = d05 ∨ d02 = d05 ∨ d03 = d05) from by
    try simp only [not_le, eq_comm]
    tauto) h19
private theorem proofC12 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h20 : d06 = d01 ∨ d06 = d02 ∨ d06 = d03) : d01 = d06 ∨ d02 = d06 ∨ d03 = d06 := by
  classical
  exact (show (d06 = d01 ∨ d06 = d02 ∨ d06 = d03) → (d01 = d06 ∨ d02 = d06 ∨ d03 = d06) from by
    try simp only [not_le, eq_comm]
    tauto) h20
private theorem proofC16 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h27 : d16 = d56 ∨ d16 = d46 ∨ d16 = d36) : d16 = d56 ∨ d16 = d46 ∨ d16 = d36 := by
  classical
  exact (show (d16 = d56 ∨ d16 = d46 ∨ d16 = d36) → (d16 = d56 ∨ d16 = d46 ∨ d16 = d36) from by
    try simp only [not_le, eq_comm]
    tauto) h27
private theorem proofC17 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h28 : d26 = d56 ∨ d26 = d46 ∨ d26 = d36) : d26 = d56 ∨ d26 = d46 ∨ d26 = d36 := by
  classical
  exact (show (d26 = d56 ∨ d26 = d46 ∨ d26 = d36) → (d26 = d56 ∨ d26 = d46 ∨ d26 = d36) from by
    try simp only [not_le, eq_comm]
    tauto) h28
private theorem proofC19 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h51 : d12 = d13 ∨ d12 = d14 ∨ d12 = d16 ∨ d13 = d14 ∨ d13 = d16 ∨ d14 = d16) : d12 = d13 ∨ d12 = d14 ∨ d12 = d16 ∨ d13 = d14 ∨ d13 = d16 ∨ d14 = d16 := by
  classical
  exact (show (d12 = d13 ∨ d12 = d14 ∨ d12 = d16 ∨ d13 = d14 ∨ d13 = d16 ∨ d14 = d16) → (d12 = d13 ∨ d12 = d14 ∨ d12 = d16 ∨ d13 = d14 ∨ d13 = d16 ∨ d14 = d16) from by
    try simp only [not_le, eq_comm]
    tauto) h51
private theorem proofC20 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h53 : d12 = d13 ∨ d12 = d15 ∨ d12 = d16 ∨ d13 = d15 ∨ d13 = d16 ∨ d15 = d16) : d12 = d13 ∨ d12 = d15 ∨ d12 = d16 ∨ d13 = d15 ∨ d13 = d16 ∨ d15 = d16 := by
  classical
  exact (show (d12 = d13 ∨ d12 = d15 ∨ d12 = d16 ∨ d13 = d15 ∨ d13 = d16 ∨ d15 = d16) → (d12 = d13 ∨ d12 = d15 ∨ d12 = d16 ∨ d13 = d15 ∨ d13 = d16 ∨ d15 = d16) from by
    try simp only [not_le, eq_comm]
    tauto) h53
private theorem proofC21 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h56 : d12 = d14 ∨ d12 = d15 ∨ d12 = d16 ∨ d14 = d15 ∨ d14 = d16 ∨ d15 = d16) : d12 = d14 ∨ d12 = d15 ∨ d12 = d16 ∨ d14 = d15 ∨ d14 = d16 ∨ d15 = d16 := by
  classical
  exact (show (d12 = d14 ∨ d12 = d15 ∨ d12 = d16 ∨ d14 = d15 ∨ d14 = d16 ∨ d15 = d16) → (d12 = d14 ∨ d12 = d15 ∨ d12 = d16 ∨ d14 = d15 ∨ d14 = d16 ∨ d15 = d16) from by
    try simp only [not_le, eq_comm]
    tauto) h56
private theorem proofC24 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h85 : d17 = d27 ∨ d17 = d37 ∨ d17 = d47 ∨ d27 = d37 ∨ d27 = d47 ∨ d37 = d47) : d17 = d27 ∨ d17 = d37 ∨ d17 = d47 ∨ d27 = d37 ∨ d27 = d47 ∨ d37 = d47 := by
  classical
  exact (show (d17 = d27 ∨ d17 = d37 ∨ d17 = d47 ∨ d27 = d37 ∨ d27 = d47 ∨ d37 = d47) → (d17 = d27 ∨ d17 = d37 ∨ d17 = d47 ∨ d27 = d37 ∨ d27 = d47 ∨ d37 = d47) from by
    try simp only [not_le, eq_comm]
    tauto) h85
private theorem proofC25 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h86 : d17 = d27 ∨ d17 = d37 ∨ d17 = d57 ∨ d27 = d37 ∨ d27 = d57 ∨ d37 = d57) : d17 = d27 ∨ d17 = d37 ∨ d17 = d57 ∨ d27 = d37 ∨ d27 = d57 ∨ d37 = d57 := by
  classical
  exact (show (d17 = d27 ∨ d17 = d37 ∨ d17 = d57 ∨ d27 = d37 ∨ d27 = d57 ∨ d37 = d57) → (d17 = d27 ∨ d17 = d37 ∨ d17 = d57 ∨ d27 = d37 ∨ d27 = d57 ∨ d37 = d57) from by
    try simp only [not_le, eq_comm]
    tauto) h86
private theorem proofC27 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h95 : d27 = d37 ∨ d27 = d47 ∨ d27 = d57 ∨ d37 = d47 ∨ d37 = d57 ∨ d47 = d57) : d27 = d37 ∨ d27 = d47 ∨ d27 = d57 ∨ d37 = d47 ∨ d37 = d57 ∨ d47 = d57 := by
  classical
  exact (show (d27 = d37 ∨ d27 = d47 ∨ d27 = d57 ∨ d37 = d47 ∨ d37 = d57 ∨ d47 = d57) → (d27 = d37 ∨ d27 = d47 ∨ d27 = d57 ∨ d37 = d47 ∨ d37 = d57 ∨ d47 = d57) from by
    try simp only [not_le, eq_comm]
    tauto) h95
private theorem proofC28 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h96 : d27 = d37 ∨ d27 = d47 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d67 ∨ d47 = d67) : d27 = d37 ∨ d27 = d47 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d67 ∨ d47 = d67 := by
  classical
  exact (show (d27 = d37 ∨ d27 = d47 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d67 ∨ d47 = d67) → (d27 = d37 ∨ d27 = d47 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d67 ∨ d47 = d67) from by
    try simp only [not_le, eq_comm]
    tauto) h96
private theorem proofC29 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h97 : d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67) : d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67 := by
  classical
  exact (show (d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67) → (d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67) from by
    try simp only [not_le, eq_comm]
    tauto) h97
private theorem proofC32 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h194 : ¬(d16 = d36 ∧ d17 = d37)) : ¬(d16 = d36) ∨ ¬(d17 = d37) := by
  classical
  exact (show (¬(d16 = d36 ∧ d17 = d37)) → (¬(d16 = d36) ∨ ¬(d17 = d37)) from by
    try simp only [not_le, eq_comm]
    tauto) h194
private theorem proofC33 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h197 : ¬(d01 = d04 ∧ d16 = d46)) : ¬(d01 = d04) ∨ ¬(d16 = d46) := by
  classical
  exact (show (¬(d01 = d04 ∧ d16 = d46)) → (¬(d01 = d04) ∨ ¬(d16 = d46)) from by
    try simp only [not_le, eq_comm]
    tauto) h197
private theorem proofC34 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h198 : ¬(d01 = d04 ∧ d17 = d47)) : ¬(d01 = d04) ∨ ¬(d17 = d47) := by
  classical
  exact (show (¬(d01 = d04 ∧ d17 = d47)) → (¬(d01 = d04) ∨ ¬(d17 = d47)) from by
    try simp only [not_le, eq_comm]
    tauto) h198
private theorem proofC36 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h205 : ¬(d01 = d05 ∧ d16 = d56)) : ¬(d01 = d05) ∨ ¬(d16 = d56) := by
  classical
  exact (show (¬(d01 = d05 ∧ d16 = d56)) → (¬(d01 = d05) ∨ ¬(d16 = d56)) from by
    try simp only [not_le, eq_comm]
    tauto) h205
private theorem proofC37 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h206 : ¬(d01 = d05 ∧ d17 = d57)) : ¬(d01 = d05) ∨ ¬(d17 = d57) := by
  classical
  exact (show (¬(d01 = d05 ∧ d17 = d57)) → (¬(d01 = d05) ∨ ¬(d17 = d57)) from by
    try simp only [not_le, eq_comm]
    tauto) h206
private theorem proofC39 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h239 : ¬(d26 = d36 ∧ d27 = d37)) : ¬(d26 = d36) ∨ ¬(d27 = d37) := by
  classical
  exact (show (¬(d26 = d36 ∧ d27 = d37)) → (¬(d26 = d36) ∨ ¬(d27 = d37)) from by
    try simp only [not_le, eq_comm]
    tauto) h239
private theorem proofC40 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h240 : ¬(d02 = d04 ∧ d12 = d14)) : ¬(d02 = d04) ∨ ¬(d12 = d14) := by
  classical
  exact (show (¬(d02 = d04 ∧ d12 = d14)) → (¬(d02 = d04) ∨ ¬(d12 = d14)) from by
    try simp only [not_le, eq_comm]
    tauto) h240
private theorem proofC41 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h242 : ¬(d02 = d04 ∧ d26 = d46)) : ¬(d02 = d04) ∨ ¬(d26 = d46) := by
  classical
  exact (show (¬(d02 = d04 ∧ d26 = d46)) → (¬(d02 = d04) ∨ ¬(d26 = d46)) from by
    try simp only [not_le, eq_comm]
    tauto) h242
private theorem proofC42 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h243 : ¬(d02 = d04 ∧ d27 = d47)) : ¬(d02 = d04) ∨ ¬(d27 = d47) := by
  classical
  exact (show (¬(d02 = d04 ∧ d27 = d47)) → (¬(d02 = d04) ∨ ¬(d27 = d47)) from by
    try simp only [not_le, eq_comm]
    tauto) h243
private theorem proofC44 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h246 : ¬(d12 = d14 ∧ d27 = d47)) : ¬(d12 = d14) ∨ ¬(d27 = d47) := by
  classical
  exact (show (¬(d12 = d14 ∧ d27 = d47)) → (¬(d12 = d14) ∨ ¬(d27 = d47)) from by
    try simp only [not_le, eq_comm]
    tauto) h246
private theorem proofC45 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h249 : ¬(d26 = d46 ∧ d27 = d47)) : ¬(d26 = d46) ∨ ¬(d27 = d47) := by
  classical
  exact (show (¬(d26 = d46 ∧ d27 = d47)) → (¬(d26 = d46) ∨ ¬(d27 = d47)) from by
    try simp only [not_le, eq_comm]
    tauto) h249
private theorem proofC49 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h256 : ¬(d26 = d56 ∧ d27 = d57)) : ¬(d26 = d56) ∨ ¬(d27 = d57) := by
  classical
  exact (show (¬(d26 = d56 ∧ d27 = d57)) → (¬(d26 = d56) ∨ ¬(d27 = d57)) from by
    try simp only [not_le, eq_comm]
    tauto) h256
private theorem proofC50 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h261 : ¬(d02 = d06 ∧ d27 = d67)) : ¬(d02 = d06) ∨ ¬(d27 = d67) := by
  classical
  exact (show (¬(d02 = d06 ∧ d27 = d67)) → (¬(d02 = d06) ∨ ¬(d27 = d67)) from by
    try simp only [not_le, eq_comm]
    tauto) h261
private theorem proofC51 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h270 : ¬(d03 = d04 ∧ d13 = d14)) : ¬(d03 = d04) ∨ ¬(d13 = d14) := by
  classical
  exact (show (¬(d03 = d04 ∧ d13 = d14)) → (¬(d03 = d04) ∨ ¬(d13 = d14)) from by
    try simp only [not_le, eq_comm]
    tauto) h270
private theorem proofC52 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h274 : ¬(d03 = d04 ∧ d37 = d47)) : ¬(d03 = d04) ∨ ¬(d37 = d47) := by
  classical
  exact (show (¬(d03 = d04 ∧ d37 = d47)) → (¬(d03 = d04) ∨ ¬(d37 = d47)) from by
    try simp only [not_le, eq_comm]
    tauto) h274
private theorem proofC53 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h285 : ¬(d03 = d05 ∧ d13 = d15)) : ¬(d03 = d05) ∨ ¬(d13 = d15) := by
  classical
  exact (show (¬(d03 = d05 ∧ d13 = d15)) → (¬(d03 = d05) ∨ ¬(d13 = d15)) from by
    try simp only [not_le, eq_comm]
    tauto) h285
private theorem proofC54 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h288 : ¬(d03 = d05 ∧ d37 = d57)) : ¬(d03 = d05) ∨ ¬(d37 = d57) := by
  classical
  exact (show (¬(d03 = d05 ∧ d37 = d57)) → (¬(d03 = d05) ∨ ¬(d37 = d57)) from by
    try simp only [not_le, eq_comm]
    tauto) h288
private theorem proofC55 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h296 : ¬(d03 = d06 ∧ d13 = d16)) : ¬(d03 = d06) ∨ ¬(d13 = d16) := by
  classical
  exact (show (¬(d03 = d06 ∧ d13 = d16)) → (¬(d03 = d06) ∨ ¬(d13 = d16)) from by
    try simp only [not_le, eq_comm]
    tauto) h296
private theorem proofC58 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h391 : d13 = d12 → d03 < d02) : ¬(d12 = d13) ∨ ¬(d02 ≤ d03) := by
  classical
  exact (show (d13 = d12 → d03 < d02) → (¬(d12 = d13) ∨ ¬(d02 ≤ d03)) from by
    try simp only [not_le, eq_comm]
    tauto) h391
private theorem proofC60 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h415 : d15 = d12 → d05 < d02) : ¬(d12 = d15) ∨ ¬(d02 ≤ d05) := by
  classical
  exact (show (d15 = d12 → d05 < d02) → (¬(d12 = d15) ∨ ¬(d02 ≤ d05)) from by
    try simp only [not_le, eq_comm]
    tauto) h415
private theorem proofC61 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h427 : d16 = d12 → d06 < d02) : ¬(d12 = d16) ∨ ¬(d02 ≤ d06) := by
  classical
  exact (show (d16 = d12 → d06 < d02) → (¬(d12 = d16) ∨ ¬(d02 ≤ d06)) from by
    try simp only [not_le, eq_comm]
    tauto) h427
private theorem proofC62 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h499 : d15 = d14 → d05 < d04) : ¬(d14 = d15) ∨ ¬(d04 ≤ d05) := by
  classical
  exact (show (d15 = d14 → d05 < d04) → (¬(d14 = d15) ∨ ¬(d04 ≤ d05)) from by
    try simp only [not_le, eq_comm]
    tauto) h499
private theorem proofC63 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h502 : d04 = d01 → d46 < d16) : ¬(d01 = d04) ∨ ¬(d16 ≤ d46) := by
  classical
  exact (show (d04 = d01 → d46 < d16) → (¬(d01 = d04) ∨ ¬(d16 ≤ d46)) from by
    try simp only [not_le, eq_comm]
    tauto) h502
private theorem proofC64 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h511 : d16 = d14 → d06 < d04) : ¬(d14 = d16) ∨ ¬(d04 ≤ d06) := by
  classical
  exact (show (d16 = d14 → d06 < d04) → (¬(d14 = d16) ∨ ¬(d04 ≤ d06)) from by
    try simp only [not_le, eq_comm]
    tauto) h511
private theorem proofC65 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h535 : d16 = d15 → d06 < d05) : ¬(d15 = d16) ∨ ¬(d05 ≤ d06) := by
  classical
  exact (show (d16 = d15 → d06 < d05) → (¬(d15 = d16) ∨ ¬(d05 ≤ d06)) from by
    try simp only [not_le, eq_comm]
    tauto) h535
private theorem proofC68 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h625 : d26 = d46 → d02 < d04) : ¬(d26 = d46) ∨ ¬(d04 ≤ d02) := by
  classical
  exact (show (d26 = d46 → d02 < d04) → (¬(d26 = d46) ∨ ¬(d04 ≤ d02)) from by
    try simp only [not_le, eq_comm]
    tauto) h625
private theorem proofC69 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h637 : d27 = d47 → d02 < d04) : ¬(d27 = d47) ∨ ¬(d04 ≤ d02) := by
  classical
  exact (show (d27 = d47 → d02 < d04) → (¬(d27 = d47) ∨ ¬(d04 ≤ d02)) from by
    try simp only [not_le, eq_comm]
    tauto) h637
private theorem proofC70 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h649 : d26 = d56 → d02 < d05) : ¬(d26 = d56) ∨ ¬(d05 ≤ d02) := by
  classical
  exact (show (d26 = d56 → d02 < d05) → (¬(d26 = d56) ∨ ¬(d05 ≤ d02)) from by
    try simp only [not_le, eq_comm]
    tauto) h649
private theorem proofC71 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h661 : d27 = d57 → d02 < d05) : ¬(d27 = d57) ∨ ¬(d05 ≤ d02) := by
  classical
  exact (show (d27 = d57 → d02 < d05) → (¬(d27 = d57) ∨ ¬(d05 ≤ d02)) from by
    try simp only [not_le, eq_comm]
    tauto) h661
private theorem proofC72 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h673 : d27 = d67 → d02 < d06) : ¬(d27 = d67) ∨ ¬(d06 ≤ d02) := by
  classical
  exact (show (d27 = d67 → d02 < d06) → (¬(d27 = d67) ∨ ¬(d06 ≤ d02)) from by
    try simp only [not_le, eq_comm]
    tauto) h673
private theorem proofC75 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h709 : d37 = d47 → d03 < d04) : ¬(d37 = d47) ∨ ¬(d04 ≤ d03) := by
  classical
  exact (show (d37 = d47 → d03 < d04) → (¬(d37 = d47) ∨ ¬(d04 ≤ d03)) from by
    try simp only [not_le, eq_comm]
    tauto) h709
private theorem proofC76 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h733 : d37 = d57 → d03 < d05) : ¬(d37 = d57) ∨ ¬(d05 ≤ d03) := by
  classical
  exact (show (d37 = d57 → d03 < d05) → (¬(d37 = d57) ∨ ¬(d05 ≤ d03)) from by
    try simp only [not_le, eq_comm]
    tauto) h733
private theorem proofC77 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h745 : d37 = d67 → d03 < d06) : ¬(d37 = d67) ∨ ¬(d06 ≤ d03) := by
  classical
  exact (show (d37 = d67 → d03 < d06) → (¬(d37 = d67) ∨ ¬(d06 ≤ d03)) from by
    try simp only [not_le, eq_comm]
    tauto) h745
private theorem proofC79 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h769 : d47 = d57 → d04 < d05) : ¬(d47 = d57) ∨ ¬(d05 ≤ d04) := by
  classical
  exact (show (d47 = d57 → d04 < d05) → (¬(d47 = d57) ∨ ¬(d05 ≤ d04)) from by
    try simp only [not_le, eq_comm]
    tauto) h769
private theorem proofC80 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h781 : d47 = d67 → d04 < d06) : ¬(d47 = d67) ∨ ¬(d06 ≤ d04) := by
  classical
  exact (show (d47 = d67 → d04 < d06) → (¬(d47 = d67) ∨ ¬(d06 ≤ d04)) from by
    try simp only [not_le, eq_comm]
    tauto) h781
private theorem proofC82 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h793 : d57 = d67 → d05 < d06) : ¬(d57 = d67) ∨ ¬(d06 ≤ d05) := by
  classical
  exact (show (d57 = d67 → d05 < d06) → (¬(d57 = d67) ∨ ¬(d06 ≤ d05)) from by
    try simp only [not_le, eq_comm]
    tauto) h793
private theorem proofC84 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h918 : d27 = d17 → d26 < d16) : ¬(d17 = d27) ∨ ¬(d16 ≤ d26) := by
  classical
  exact (show (d27 = d17 → d26 < d16) → (¬(d17 = d27) ∨ ¬(d16 ≤ d26)) from by
    try simp only [not_le, eq_comm]
    tauto) h918
private theorem proofC85 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h990 : d37 = d17 → d36 < d16) : ¬(d17 = d37) ∨ ¬(d16 ≤ d36) := by
  classical
  exact (show (d37 = d17 → d36 < d16) → (¬(d17 = d37) ∨ ¬(d16 ≤ d36)) from by
    try simp only [not_le, eq_comm]
    tauto) h990
private theorem proofC86 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (h1110 : d37 = d27 → d36 < d26) : ¬(d27 = d37) ∨ ¬(d26 ≤ d36) := by
  classical
  exact (show (d37 = d27 → d36 < d26) → (¬(d27 = d37) ∨ ¬(d26 ≤ d36)) from by
    try simp only [not_le, eq_comm]
    tauto) h1110
private theorem proofC88 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d01 = d04) ∨ d04 ≤ d01 := by
  classical
  by_cases h : d01 = d04
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC90 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d02 = d04) ∨ d02 ≤ d04 := by
  classical
  by_cases h : d02 = d04
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC91 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d02 = d04) ∨ d04 ≤ d02 := by
  classical
  by_cases h : d02 = d04
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC93 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d03 = d04) ∨ d03 ≤ d04 := by
  classical
  by_cases h : d03 = d04
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC94 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d03 = d04) ∨ d04 ≤ d03 := by
  classical
  by_cases h : d03 = d04
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC97 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d01 = d05) ∨ d05 ≤ d01 := by
  classical
  by_cases h : d01 = d05
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC99 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d02 = d05) ∨ d02 ≤ d05 := by
  classical
  by_cases h : d02 = d05
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC100 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d02 = d05) ∨ d05 ≤ d02 := by
  classical
  by_cases h : d02 = d05
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC102 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d03 = d05) ∨ d03 ≤ d05 := by
  classical
  by_cases h : d03 = d05
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC103 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d03 = d05) ∨ d05 ≤ d03 := by
  classical
  by_cases h : d03 = d05
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC106 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d01 = d06) ∨ d06 ≤ d01 := by
  classical
  by_cases h : d01 = d06
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC109 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d02 = d06) ∨ d06 ≤ d02 := by
  classical
  by_cases h : d02 = d06
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC111 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d03 = d06) ∨ d03 ≤ d06 := by
  classical
  by_cases h : d03 = d06
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC112 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d03 = d06) ∨ d06 ≤ d03 := by
  classical
  by_cases h : d03 = d06
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC141 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d16 = d56) ∨ d16 ≤ d56 := by
  classical
  by_cases h : d16 = d56
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC144 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d16 = d46) ∨ d16 ≤ d46 := by
  classical
  by_cases h : d16 = d46
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC147 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d16 = d36) ∨ d16 ≤ d36 := by
  classical
  by_cases h : d16 = d36
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC150 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d26 = d56) ∨ d26 ≤ d56 := by
  classical
  by_cases h : d26 = d56
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC153 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d26 = d46) ∨ d26 ≤ d46 := by
  classical
  by_cases h : d26 = d46
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC157 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d26 = d36) ∨ d36 ≤ d26 := by
  classical
  by_cases h : d26 = d36
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC201 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d27 = d47) ∨ d27 ≤ d47 := by
  classical
  by_cases h : d27 = d47
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC202 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d27 = d47) ∨ d47 ≤ d27 := by
  classical
  by_cases h : d27 = d47
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC215 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d47 ≤ d57) ∨ ¬(d57 ≤ d47) ∨ d47 = d57 := by
  classical
  by_cases h1 : d47 ≤ d57
  · by_cases h2 : d57 ≤ d47
    · exact Or.inr (Or.inr (le_antisymm h1 h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC228 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d27 = d57) ∨ d27 ≤ d57 := by
  classical
  by_cases h : d27 = d57
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC229 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d27 = d57) ∨ d57 ≤ d27 := by
  classical
  by_cases h : d27 = d57
  · exact Or.inr (h ▸ le_rfl)
  · exact Or.inl h
private theorem proofC243 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d01 ≤ d02 ∨ d02 ≤ d01 := by
  classical
  exact le_total _ _
private theorem proofC244 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d01 ≤ d03 ∨ d03 ≤ d01 := by
  classical
  exact le_total _ _
private theorem proofC265 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d02 ≤ d03 ∨ d03 ≤ d02 := by
  classical
  exact le_total _ _
private theorem proofC267 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d02 ≤ d05 ∨ d05 ≤ d02 := by
  classical
  exact le_total _ _
private theorem proofC268 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d02 ≤ d06 ∨ d06 ≤ d02 := by
  classical
  exact le_total _ _
private theorem proofC306 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d04 ≤ d05 ∨ d05 ≤ d04 := by
  classical
  exact le_total _ _
private theorem proofC307 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d04 ≤ d06 ∨ d06 ≤ d04 := by
  classical
  exact le_total _ _
private theorem proofC325 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d05 ≤ d06 ∨ d06 ≤ d05 := by
  classical
  exact le_total _ _
private theorem proofC476 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d36 ≤ d46 ∨ d46 ≤ d36 := by
  classical
  exact le_total _ _
private theorem proofC478 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d36 ≤ d56 ∨ d56 ≤ d36 := by
  classical
  exact le_total _ _
private theorem proofC487 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : d46 ≤ d56 ∨ d56 ≤ d46 := by
  classical
  exact le_total _ _
private theorem proofC497 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d01 ≤ d02) ∨ ¬(d02 ≤ d04) ∨ d01 ≤ d04 := by
  classical
  by_cases h1 : d01 ≤ d02
  · by_cases h2 : d02 ≤ d04
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC498 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d01 ≤ d02) ∨ ¬(d02 ≤ d05) ∨ d01 ≤ d05 := by
  classical
  by_cases h1 : d01 ≤ d02
  · by_cases h2 : d02 ≤ d05
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1003 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d02 ≤ d04) ∨ ¬(d04 ≤ d06) ∨ d02 ≤ d06 := by
  classical
  by_cases h1 : d02 ≤ d04
  · by_cases h2 : d04 ≤ d06
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1024 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d02 ≤ d05) ∨ ¬(d05 ≤ d06) ∨ d02 ≤ d06 := by
  classical
  by_cases h1 : d02 ≤ d05
  · by_cases h2 : d05 ≤ d06
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1045 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d02 ≤ d06) ∨ ¬(d06 ≤ d05) ∨ d02 ≤ d05 := by
  classical
  by_cases h1 : d02 ≤ d06
  · by_cases h2 : d06 ≤ d05
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1882 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d04 ≤ d01) ∨ ¬(d01 ≤ d02) ∨ d04 ≤ d02 := by
  classical
  by_cases h1 : d04 ≤ d01
  · by_cases h2 : d01 ≤ d02
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1883 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d04 ≤ d01) ∨ ¬(d01 ≤ d03) ∨ d04 ≤ d03 := by
  classical
  by_cases h1 : d04 ≤ d01
  · by_cases h2 : d01 ≤ d03
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1904 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d04 ≤ d02) ∨ ¬(d02 ≤ d03) ∨ d04 ≤ d03 := by
  classical
  by_cases h1 : d04 ≤ d02
  · by_cases h2 : d02 ≤ d03
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1927 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d04 ≤ d03) ∨ ¬(d03 ≤ d06) ∨ d04 ≤ d06 := by
  classical
  by_cases h1 : d04 ≤ d03
  · by_cases h2 : d03 ≤ d06
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1946 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d04 ≤ d05) ∨ ¬(d05 ≤ d02) ∨ d04 ≤ d02 := by
  classical
  by_cases h1 : d04 ≤ d05
  · by_cases h2 : d05 ≤ d02
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC1969 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d04 ≤ d06) ∨ ¬(d06 ≤ d05) ∨ d04 ≤ d05 := by
  classical
  by_cases h1 : d04 ≤ d06
  · by_cases h2 : d06 ≤ d05
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2344 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d05 ≤ d01) ∨ ¬(d01 ≤ d02) ∨ d05 ≤ d02 := by
  classical
  by_cases h1 : d05 ≤ d01
  · by_cases h2 : d01 ≤ d02
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2366 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d05 ≤ d02) ∨ ¬(d02 ≤ d03) ∨ d05 ≤ d03 := by
  classical
  by_cases h1 : d05 ≤ d02
  · by_cases h2 : d02 ≤ d03
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2367 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d05 ≤ d02) ∨ ¬(d02 ≤ d04) ∨ d05 ≤ d04 := by
  classical
  by_cases h1 : d05 ≤ d02
  · by_cases h2 : d02 ≤ d04
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2388 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d05 ≤ d03) ∨ ¬(d03 ≤ d04) ∨ d05 ≤ d04 := by
  classical
  by_cases h1 : d05 ≤ d03
  · by_cases h2 : d03 ≤ d04
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2389 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d05 ≤ d03) ∨ ¬(d03 ≤ d06) ∨ d05 ≤ d06 := by
  classical
  by_cases h1 : d05 ≤ d03
  · by_cases h2 : d03 ≤ d06
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2430 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d05 ≤ d06) ∨ ¬(d06 ≤ d03) ∨ d05 ≤ d03 := by
  classical
  by_cases h1 : d05 ≤ d06
  · by_cases h2 : d06 ≤ d03
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2431 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d05 ≤ d06) ∨ ¬(d06 ≤ d04) ∨ d05 ≤ d04 := by
  classical
  by_cases h1 : d05 ≤ d06
  · by_cases h2 : d06 ≤ d04
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2806 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d01) ∨ ¬(d01 ≤ d02) ∨ d06 ≤ d02 := by
  classical
  by_cases h1 : d06 ≤ d01
  · by_cases h2 : d01 ≤ d02
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2807 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d01) ∨ ¬(d01 ≤ d03) ∨ d06 ≤ d03 := by
  classical
  by_cases h1 : d06 ≤ d01
  · by_cases h2 : d01 ≤ d03
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2808 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d01) ∨ ¬(d01 ≤ d04) ∨ d06 ≤ d04 := by
  classical
  by_cases h1 : d06 ≤ d01
  · by_cases h2 : d01 ≤ d04
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2809 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d01) ∨ ¬(d01 ≤ d05) ∨ d06 ≤ d05 := by
  classical
  by_cases h1 : d06 ≤ d01
  · by_cases h2 : d01 ≤ d05
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2828 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d02) ∨ ¬(d02 ≤ d03) ∨ d06 ≤ d03 := by
  classical
  by_cases h1 : d06 ≤ d02
  · by_cases h2 : d02 ≤ d03
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2829 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d02) ∨ ¬(d02 ≤ d04) ∨ d06 ≤ d04 := by
  classical
  by_cases h1 : d06 ≤ d02
  · by_cases h2 : d02 ≤ d04
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2830 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d02) ∨ ¬(d02 ≤ d05) ∨ d06 ≤ d05 := by
  classical
  by_cases h1 : d06 ≤ d02
  · by_cases h2 : d02 ≤ d05
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2850 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d04) ∨ d06 ≤ d04 := by
  classical
  by_cases h1 : d06 ≤ d03
  · by_cases h2 : d03 ≤ d04
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2851 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d05) ∨ d06 ≤ d05 := by
  classical
  by_cases h1 : d06 ≤ d03
  · by_cases h2 : d03 ≤ d05
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC2891 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d06 ≤ d05) ∨ ¬(d05 ≤ d02) ∨ d06 ≤ d02 := by
  classical
  by_cases h1 : d06 ≤ d05
  · by_cases h2 : d05 ≤ d02
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC5906 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d16 ≤ d36) ∨ ¬(d36 ≤ d26) ∨ d16 ≤ d26 := by
  classical
  by_cases h1 : d16 ≤ d36
  · by_cases h2 : d36 ≤ d26
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC5950 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d16 ≤ d46) ∨ ¬(d46 ≤ d36) ∨ d16 ≤ d36 := by
  classical
  by_cases h1 : d16 ≤ d46
  · by_cases h2 : d46 ≤ d36
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC5994 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d16 ≤ d56) ∨ ¬(d56 ≤ d46) ∨ d16 ≤ d46 := by
  classical
  by_cases h1 : d16 ≤ d56
  · by_cases h2 : d56 ≤ d46
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC7336 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d26 ≤ d46) ∨ ¬(d46 ≤ d36) ∨ d26 ≤ d36 := by
  classical
  by_cases h1 : d26 ≤ d46
  · by_cases h2 : d46 ≤ d36
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC7378 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d26 ≤ d56) ∨ ¬(d56 ≤ d36) ∨ d26 ≤ d36 := by
  classical
  by_cases h1 : d26 ≤ d56
  · by_cases h2 : d56 ≤ d36
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC9608 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d47 ≤ d27) ∨ ¬(d27 ≤ d57) ∨ d47 ≤ d57 := by
  classical
  by_cases h1 : d47 ≤ d27
  · by_cases h2 : d27 ≤ d57
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC10531 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)  : ¬(d57 ≤ d27) ∨ ¬(d27 ≤ d47) ∨ d57 ≤ d47 := by
  classical
  by_cases h1 : d57 ≤ d27
  · by_cases h2 : d27 ≤ d47
    · exact Or.inr (Or.inr (h1.trans h2))
    · exact Or.inr (Or.inl h2)
  · exact Or.inl h1
private theorem proofC11122 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C1 : ¬(d02 ≤ d01)) (C243 : d01 ≤ d02 ∨ d02 ≤ d01) : d01 ≤ d02 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d01 ≤ d02) := fun h => hN (h)
  have U0 : ¬(d02 ≤ d01) := C1
  rcases C243 with H | H
  · exact (N0 H).elim
  · exact (U0 H).elim
private theorem proofC11123 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C2 : ¬(d03 ≤ d01)) (C244 : d01 ≤ d03 ∨ d03 ≤ d01) : d01 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d01 ≤ d03) := fun h => hN (h)
  have U0 : ¬(d03 ≤ d01) := C2
  rcases C244 with H | H
  · exact (N0 H).elim
  · exact (U0 H).elim
private theorem proofC11124 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C4 : ¬(d03 ≤ d02)) (C265 : d02 ≤ d03 ∨ d03 ≤ d02) : d02 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d02 ≤ d03) := fun h => hN (h)
  have U0 : ¬(d03 ≤ d02) := C4
  rcases C265 with H | H
  · exact (N0 H).elim
  · exact (U0 H).elim
private theorem proofC11125 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C58 : ¬(d12 = d13) ∨ ¬(d02 ≤ d03)) (C11124 : d02 ≤ d03) : ¬(d12 = d13) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d12 = d13 := Classical.not_not.mp (fun h => hN (h))
  have U0 : d02 ≤ d03 := C11124
  rcases C58 with H | H
  · exact (H N0).elim
  · exact (H U0).elim
private theorem proofC11129 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C6 : ¬(d36 ≤ d46)) (C476 : d36 ≤ d46 ∨ d46 ≤ d36) : d46 ≤ d36 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d46 ≤ d36) := fun h => hN (h)
  have U0 : ¬(d36 ≤ d46) := C6
  rcases C476 with H | H
  · exact (U0 H).elim
  · exact (N0 H).elim
private theorem proofC11130 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C7 : ¬(d36 ≤ d56)) (C478 : d36 ≤ d56 ∨ d56 ≤ d36) : d56 ≤ d36 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d56 ≤ d36) := fun h => hN (h)
  have U0 : ¬(d36 ≤ d56) := C7
  rcases C478 with H | H
  · exact (U0 H).elim
  · exact (N0 H).elim
private theorem proofC11131 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C8 : ¬(d46 ≤ d56)) (C487 : d46 ≤ d56 ∨ d56 ≤ d46) : d56 ≤ d46 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d56 ≤ d46) := fun h => hN (h)
  have U0 : ¬(d46 ≤ d56) := C8
  rcases C487 with H | H
  · exact (U0 H).elim
  · exact (N0 H).elim
private theorem proofC11132 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C497 : ¬(d01 ≤ d02) ∨ ¬(d02 ≤ d04) ∨ d01 ≤ d04) (C11122 : d01 ≤ d02) : ¬(d02 ≤ d04) ∨ d01 ≤ d04 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d02 ≤ d04 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d01 ≤ d04) := fun h => hN (Or.inr (h))
  have U0 : d01 ≤ d02 := C11122
  rcases C497 with H | H | H
  · exact (H U0).elim
  · exact (H N0).elim
  · exact (N1 H).elim
private theorem proofC11133 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C498 : ¬(d01 ≤ d02) ∨ ¬(d02 ≤ d05) ∨ d01 ≤ d05) (C11122 : d01 ≤ d02) : ¬(d02 ≤ d05) ∨ d01 ≤ d05 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d02 ≤ d05 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d01 ≤ d05) := fun h => hN (Or.inr (h))
  have U0 : d01 ≤ d02 := C11122
  rcases C498 with H | H | H
  · exact (H U0).elim
  · exact (H N0).elim
  · exact (N1 H).elim
private theorem proofC11292 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C1882 : ¬(d04 ≤ d01) ∨ ¬(d01 ≤ d02) ∨ d04 ≤ d02) (C11122 : d01 ≤ d02) : ¬(d04 ≤ d01) ∨ d04 ≤ d02 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d04 ≤ d01 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d04 ≤ d02) := fun h => hN (Or.inr (h))
  have U0 : d01 ≤ d02 := C11122
  rcases C1882 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11293 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C1883 : ¬(d04 ≤ d01) ∨ ¬(d01 ≤ d03) ∨ d04 ≤ d03) (C11123 : d01 ≤ d03) : ¬(d04 ≤ d01) ∨ d04 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d04 ≤ d01 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d04 ≤ d03) := fun h => hN (Or.inr (h))
  have U0 : d01 ≤ d03 := C11123
  rcases C1883 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11294 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C1904 : ¬(d04 ≤ d02) ∨ ¬(d02 ≤ d03) ∨ d04 ≤ d03) (C11124 : d02 ≤ d03) : ¬(d04 ≤ d02) ∨ d04 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d04 ≤ d02 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d04 ≤ d03) := fun h => hN (Or.inr (h))
  have U0 : d02 ≤ d03 := C11124
  rcases C1904 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11301 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C2344 : ¬(d05 ≤ d01) ∨ ¬(d01 ≤ d02) ∨ d05 ≤ d02) (C11122 : d01 ≤ d02) : ¬(d05 ≤ d01) ∨ d05 ≤ d02 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d05 ≤ d01 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d05 ≤ d02) := fun h => hN (Or.inr (h))
  have U0 : d01 ≤ d02 := C11122
  rcases C2344 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11303 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C2366 : ¬(d05 ≤ d02) ∨ ¬(d02 ≤ d03) ∨ d05 ≤ d03) (C11124 : d02 ≤ d03) : ¬(d05 ≤ d02) ∨ d05 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d05 ≤ d02 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d05 ≤ d03) := fun h => hN (Or.inr (h))
  have U0 : d02 ≤ d03 := C11124
  rcases C2366 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11310 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C2806 : ¬(d06 ≤ d01) ∨ ¬(d01 ≤ d02) ∨ d06 ≤ d02) (C11122 : d01 ≤ d02) : ¬(d06 ≤ d01) ∨ d06 ≤ d02 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d06 ≤ d01 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d06 ≤ d02) := fun h => hN (Or.inr (h))
  have U0 : d01 ≤ d02 := C11122
  rcases C2806 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11311 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C2807 : ¬(d06 ≤ d01) ∨ ¬(d01 ≤ d03) ∨ d06 ≤ d03) (C11123 : d01 ≤ d03) : ¬(d06 ≤ d01) ∨ d06 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d06 ≤ d01 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d06 ≤ d03) := fun h => hN (Or.inr (h))
  have U0 : d01 ≤ d03 := C11123
  rcases C2807 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11313 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C2828 : ¬(d06 ≤ d02) ∨ ¬(d02 ≤ d03) ∨ d06 ≤ d03) (C11124 : d02 ≤ d03) : ¬(d06 ≤ d02) ∨ d06 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d06 ≤ d02 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d06 ≤ d03) := fun h => hN (Or.inr (h))
  have U0 : d02 ≤ d03 := C11124
  rcases C2828 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11424 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C5950 : ¬(d16 ≤ d46) ∨ ¬(d46 ≤ d36) ∨ d16 ≤ d36) (C11129 : d46 ≤ d36) : ¬(d16 ≤ d46) ∨ d16 ≤ d36 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d16 ≤ d46 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d16 ≤ d36) := fun h => hN (Or.inr (h))
  have U0 : d46 ≤ d36 := C11129
  rcases C5950 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11426 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C5994 : ¬(d16 ≤ d56) ∨ ¬(d56 ≤ d46) ∨ d16 ≤ d46) (C11131 : d56 ≤ d46) : ¬(d16 ≤ d56) ∨ d16 ≤ d46 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d16 ≤ d56 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d16 ≤ d46) := fun h => hN (Or.inr (h))
  have U0 : d56 ≤ d46 := C11131
  rcases C5994 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11465 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C7336 : ¬(d26 ≤ d46) ∨ ¬(d46 ≤ d36) ∨ d26 ≤ d36) (C11129 : d46 ≤ d36) : ¬(d26 ≤ d46) ∨ d26 ≤ d36 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d26 ≤ d46 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d26 ≤ d36) := fun h => hN (Or.inr (h))
  have U0 : d46 ≤ d36 := C11129
  rcases C7336 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11466 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C7378 : ¬(d26 ≤ d56) ∨ ¬(d56 ≤ d36) ∨ d26 ≤ d36) (C11130 : d56 ≤ d36) : ¬(d26 ≤ d56) ∨ d26 ≤ d36 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d26 ≤ d56 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d26 ≤ d36) := fun h => hN (Or.inr (h))
  have U0 : d56 ≤ d36 := C11130
  rcases C7378 with H | H | H
  · exact (H N0).elim
  · exact (H U0).elim
  · exact (N1 H).elim
private theorem proofC11651 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C10 : d01 = d04 ∨ d02 = d04 ∨ d03 = d04) (C52 : ¬(d03 = d04) ∨ ¬(d37 = d47)) (C75 : ¬(d37 = d47) ∨ ¬(d04 ≤ d03)) (C88 : ¬(d01 = d04) ∨ d04 ≤ d01) (C91 : ¬(d02 = d04) ∨ d04 ≤ d02) (C11293 : ¬(d04 ≤ d01) ∨ d04 ≤ d03) (C11294 : ¬(d04 ≤ d02) ∨ d04 ≤ d03) : ¬(d37 = d47) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d37 = d47 := Classical.not_not.mp (fun h => hN (h))
  have U0 : ¬(d03 = d04) := by
    rcases C52 with H | H
    · exact H
    · exact (H N0).elim
  have U1 : ¬(d04 ≤ d03) := by
    rcases C75 with H | H
    · exact (H N0).elim
    · exact H
  have U2 : ¬(d04 ≤ d01) := by
    rcases C11293 with H | H
    · exact H
    · exact (U1 H).elim
  have U3 : ¬(d04 ≤ d02) := by
    rcases C11294 with H | H
    · exact H
    · exact (U1 H).elim
  have U4 : ¬(d01 = d04) := by
    rcases C88 with H | H
    · exact H
    · exact (U2 H).elim
  have U5 : ¬(d02 = d04) := by
    rcases C91 with H | H
    · exact H
    · exact (U3 H).elim
  rcases C10 with H | H | H
  · exact (U4 H).elim
  · exact (U5 H).elim
  · exact (U0 H).elim
private theorem proofC11653 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C11 : d01 = d05 ∨ d02 = d05 ∨ d03 = d05) (C97 : ¬(d01 = d05) ∨ d05 ≤ d01) (C100 : ¬(d02 = d05) ∨ d05 ≤ d02) (C11301 : ¬(d05 ≤ d01) ∨ d05 ≤ d02) : d05 ≤ d02 ∨ d03 = d05 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d05 ≤ d02) := fun h => hN (Or.inl h)
  have N1 : ¬(d03 = d05) := fun h => hN (Or.inr (h))
  have U0 : ¬(d02 = d05) := by
    rcases C100 with H | H
    · exact H
    · exact (N0 H).elim
  have U1 : ¬(d05 ≤ d01) := by
    rcases C11301 with H | H
    · exact H
    · exact (N0 H).elim
  have U2 : d01 = d05 := by
    rcases C11 with H | H | H
    · exact H
    · exact (U0 H).elim
    · exact (N1 H).elim
  rcases C97 with H | H
  · exact (H U2).elim
  · exact (U1 H).elim
private theorem proofC11654 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C10 : d01 = d04 ∨ d02 = d04 ∨ d03 = d04) (C16 : d16 = d56 ∨ d16 = d46 ∨ d16 = d36) (C17 : d26 = d56 ∨ d26 = d46 ∨ d26 = d36) (C24 : d17 = d27 ∨ d17 = d37 ∨ d17 = d47 ∨ d27 = d37 ∨ d27 = d47 ∨ d37 = d47) (C32 : ¬(d16 = d36) ∨ ¬(d17 = d37)) (C33 : ¬(d01 = d04) ∨ ¬(d16 = d46)) (C34 : ¬(d01 = d04) ∨ ¬(d17 = d47)) (C39 : ¬(d26 = d36) ∨ ¬(d27 = d37)) (C63 : ¬(d01 = d04) ∨ ¬(d16 ≤ d46)) (C68 : ¬(d26 = d46) ∨ ¬(d04 ≤ d02)) (C70 : ¬(d26 = d56) ∨ ¬(d05 ≤ d02)) (C84 : ¬(d17 = d27) ∨ ¬(d16 ≤ d26)) (C90 : ¬(d02 = d04) ∨ d02 ≤ d04) (C93 : ¬(d03 = d04) ∨ d03 ≤ d04) (C102 : ¬(d03 = d05) ∨ d03 ≤ d05) (C141 : ¬(d16 = d56) ∨ d16 ≤ d56) (C147 : ¬(d16 = d36) ∨ d16 ≤ d36) (C157 : ¬(d26 = d36) ∨ d36 ≤ d26) (C306 : d04 ≤ d05 ∨ d05 ≤ d04) (C1946 : ¬(d04 ≤ d05) ∨ ¬(d05 ≤ d02) ∨ d04 ≤ d02) (C2367 : ¬(d05 ≤ d02) ∨ ¬(d02 ≤ d04) ∨ d05 ≤ d04) (C2850 : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d04) ∨ d06 ≤ d04) (C2851 : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d05) ∨ d06 ≤ d05) (C5906 : ¬(d16 ≤ d36) ∨ ¬(d36 ≤ d26) ∨ d16 ≤ d26) (C11426 : ¬(d16 ≤ d56) ∨ d16 ≤ d46) (C11651 : ¬(d37 = d47)) (C11653 : d05 ≤ d02 ∨ d03 = d05) : ¬(d06 ≤ d03) ∨ d27 = d47 ∨ d06 ≤ d04 ∨ d05 ≤ d04 ∨ d06 ≤ d05 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d06 ≤ d03 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d27 = d47) := fun h => hN (Or.inr (Or.inl h))
  have N2 : ¬(d06 ≤ d04) := fun h => hN (Or.inr (Or.inr (Or.inl h)))
  have N3 : ¬(d05 ≤ d04) := fun h => hN (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have N4 : ¬(d06 ≤ d05) := fun h => hN (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
  have U0 : ¬(d37 = d47) := C11651
  have U1 : d04 ≤ d05 := by
    rcases C306 with H | H
    · exact H
    · exact (N3 H).elim
  have U2 : ¬(d03 ≤ d04) := by
    rcases C2850 with H | H | H
    · exact (H N0).elim
    · exact H
    · exact (N2 H).elim
  have U3 : ¬(d03 ≤ d05) := by
    rcases C2851 with H | H | H
    · exact (H N0).elim
    · exact H
    · exact (N4 H).elim
  have U4 : ¬(d03 = d04) := by
    rcases C93 with H | H
    · exact H
    · exact (U2 H).elim
  have U5 : ¬(d03 = d05) := by
    rcases C102 with H | H
    · exact H
    · exact (U3 H).elim
  have U6 : d05 ≤ d02 := by
    rcases C11653 with H | H
    · exact H
    · exact (U5 H).elim
  have U7 : ¬(d26 = d56) := by
    rcases C70 with H | H
    · exact H
    · exact (H U6).elim
  have U8 : d04 ≤ d02 := by
    rcases C1946 with H | H | H
    · exact (H U1).elim
    · exact (H U6).elim
    · exact H
  have U9 : ¬(d02 ≤ d04) := by
    rcases C2367 with H | H | H
    · exact (H U6).elim
    · exact H
    · exact (N3 H).elim
  have U10 : ¬(d26 = d46) := by
    rcases C68 with H | H
    · exact H
    · exact (H U8).elim
  have U11 : ¬(d02 = d04) := by
    rcases C90 with H | H
    · exact H
    · exact (U9 H).elim
  have U12 : d26 = d36 := by
    rcases C17 with H | H | H
    · exact (U7 H).elim
    · exact (U10 H).elim
    · exact H
  have U13 : d01 = d04 := by
    rcases C10 with H | H | H
    · exact H
    · exact (U11 H).elim
    · exact (U4 H).elim
  have U14 : ¬(d27 = d37) := by
    rcases C39 with H | H
    · exact (H U12).elim
    · exact H
  have U15 : d36 ≤ d26 := by
    rcases C157 with H | H
    · exact (H U12).elim
    · exact H
  have U16 : ¬(d16 = d46) := by
    rcases C33 with H | H
    · exact (H U13).elim
    · exact H
  have U17 : ¬(d17 = d47) := by
    rcases C34 with H | H
    · exact (H U13).elim
    · exact H
  have U18 : ¬(d16 ≤ d46) := by
    rcases C63 with H | H
    · exact (H U13).elim
    · exact H
  have U19 : ¬(d16 ≤ d56) := by
    rcases C11426 with H | H
    · exact H
    · exact (U18 H).elim
  have U20 : ¬(d16 = d56) := by
    rcases C141 with H | H
    · exact H
    · exact (U19 H).elim
  have U21 : d16 = d36 := by
    rcases C16 with H | H | H
    · exact (U20 H).elim
    · exact (U16 H).elim
    · exact H
  have U22 : ¬(d17 = d37) := by
    rcases C32 with H | H
    · exact (H U21).elim
    · exact H
  have U23 : d16 ≤ d36 := by
    rcases C147 with H | H
    · exact (H U21).elim
    · exact H
  have U24 : d17 = d27 := by
    rcases C24 with H | H | H | H | H | H
    · exact H
    · exact (U22 H).elim
    · exact (U17 H).elim
    · exact (U14 H).elim
    · exact (N1 H).elim
    · exact (U0 H).elim
  have U25 : d16 ≤ d26 := by
    rcases C5906 with H | H | H
    · exact (H U23).elim
    · exact (H U15).elim
    · exact H
  rcases C84 with H | H
  · exact (H U24).elim
  · exact (H U25).elim
private theorem proofC11655 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C12 : d01 = d06 ∨ d02 = d06 ∨ d03 = d06) (C106 : ¬(d01 = d06) ∨ d06 ≤ d01) (C109 : ¬(d02 = d06) ∨ d06 ≤ d02) (C112 : ¬(d03 = d06) ∨ d06 ≤ d03) (C11311 : ¬(d06 ≤ d01) ∨ d06 ≤ d03) (C11313 : ¬(d06 ≤ d02) ∨ d06 ≤ d03) : d06 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d06 ≤ d03) := fun h => hN (h)
  have U0 : ¬(d03 = d06) := by
    rcases C112 with H | H
    · exact H
    · exact (N0 H).elim
  have U1 : ¬(d06 ≤ d01) := by
    rcases C11311 with H | H
    · exact H
    · exact (N0 H).elim
  have U2 : ¬(d06 ≤ d02) := by
    rcases C11313 with H | H
    · exact H
    · exact (N0 H).elim
  have U3 : ¬(d01 = d06) := by
    rcases C106 with H | H
    · exact H
    · exact (U1 H).elim
  have U4 : ¬(d02 = d06) := by
    rcases C109 with H | H
    · exact H
    · exact (U2 H).elim
  rcases C12 with H | H | H
  · exact (U3 H).elim
  · exact (U4 H).elim
  · exact (U0 H).elim
private theorem proofC11660 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C77 : ¬(d37 = d67) ∨ ¬(d06 ≤ d03)) (C11655 : d06 ≤ d03) : ¬(d37 = d67) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d37 = d67 := Classical.not_not.mp (fun h => hN (h))
  have U0 : d06 ≤ d03 := C11655
  rcases C77 with H | H
  · exact (H N0).elim
  · exact (H U0).elim
private theorem proofC11661 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C10 : d01 = d04 ∨ d02 = d04 ∨ d03 = d04) (C12 : d01 = d06 ∨ d02 = d06 ∨ d03 = d06) (C19 : d12 = d13 ∨ d12 = d14 ∨ d12 = d16 ∨ d13 = d14 ∨ d13 = d16 ∨ d14 = d16) (C42 : ¬(d02 = d04) ∨ ¬(d27 = d47)) (C44 : ¬(d12 = d14) ∨ ¬(d27 = d47)) (C51 : ¬(d03 = d04) ∨ ¬(d13 = d14)) (C55 : ¬(d03 = d06) ∨ ¬(d13 = d16)) (C61 : ¬(d12 = d16) ∨ ¬(d02 ≤ d06)) (C64 : ¬(d14 = d16) ∨ ¬(d04 ≤ d06)) (C69 : ¬(d27 = d47) ∨ ¬(d04 ≤ d02)) (C88 : ¬(d01 = d04) ∨ d04 ≤ d01) (C94 : ¬(d03 = d04) ∨ d04 ≤ d03) (C106 : ¬(d01 = d06) ∨ d06 ≤ d01) (C109 : ¬(d02 = d06) ∨ d06 ≤ d02) (C111 : ¬(d03 = d06) ∨ d03 ≤ d06) (C325 : d05 ≤ d06 ∨ d06 ≤ d05) (C1024 : ¬(d02 ≤ d05) ∨ ¬(d05 ≤ d06) ∨ d02 ≤ d06) (C1927 : ¬(d04 ≤ d03) ∨ ¬(d03 ≤ d06) ∨ d04 ≤ d06) (C2809 : ¬(d06 ≤ d01) ∨ ¬(d01 ≤ d05) ∨ d06 ≤ d05) (C2830 : ¬(d06 ≤ d02) ∨ ¬(d02 ≤ d05) ∨ d06 ≤ d05) (C11125 : ¬(d12 = d13)) (C11133 : ¬(d02 ≤ d05) ∨ d01 ≤ d05) (C11292 : ¬(d04 ≤ d01) ∨ d04 ≤ d02) : ¬(d02 ≤ d05) ∨ ¬(d27 = d47) ∨ d06 ≤ d05 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d02 ≤ d05 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : d27 = d47 := Classical.not_not.mp (fun h => hN (Or.inr (Or.inl h)))
  have N2 : ¬(d06 ≤ d05) := fun h => hN (Or.inr (Or.inr (h)))
  have U0 : ¬(d12 = d13) := C11125
  have U1 : ¬(d02 = d04) := by
    rcases C42 with H | H
    · exact H
    · exact (H N1).elim
  have U2 : ¬(d04 ≤ d02) := by
    rcases C69 with H | H
    · exact (H N1).elim
    · exact H
  have U3 : ¬(d04 ≤ d01) := by
    rcases C11292 with H | H
    · exact H
    · exact (U2 H).elim
  have U4 : ¬(d01 = d04) := by
    rcases C88 with H | H
    · exact H
    · exact (U3 H).elim
  have U5 : d03 = d04 := by
    rcases C10 with H | H | H
    · exact (U4 H).elim
    · exact (U1 H).elim
    · exact H
  have U6 : d04 ≤ d03 := by
    rcases C94 with H | H
    · exact (H U5).elim
    · exact H
  have U7 : ¬(d13 = d14) := by
    rcases C51 with H | H
    · exact (H U5).elim
    · exact H
  have U8 : ¬(d12 = d14) := by
    rcases C44 with H | H
    · exact H
    · exact (H N1).elim
  have U9 : d05 ≤ d06 := by
    rcases C325 with H | H
    · exact H
    · exact (N2 H).elim
  have U10 : d01 ≤ d05 := by
    rcases C11133 with H | H
    · exact (H N0).elim
    · exact H
  have U11 : ¬(d06 ≤ d02) := by
    rcases C2830 with H | H | H
    · exact H
    · exact (H N0).elim
    · exact (N2 H).elim
  have U12 : d02 ≤ d06 := by
    rcases C1024 with H | H | H
    · exact (H N0).elim
    · exact (H U9).elim
    · exact H
  have U13 : ¬(d06 ≤ d01) := by
    rcases C2809 with H | H | H
    · exact H
    · exact (H U10).elim
    · exact (N2 H).elim
  have U14 : ¬(d02 = d06) := by
    rcases C109 with H | H
    · exact H
    · exact (U11 H).elim
  have U15 : ¬(d12 = d16) := by
    rcases C61 with H | H
    · exact H
    · exact (H U12).elim
  have U16 : ¬(d01 = d06) := by
    rcases C106 with H | H
    · exact H
    · exact (U13 H).elim
  have U17 : d03 = d06 := by
    rcases C12 with H | H | H
    · exact (U16 H).elim
    · exact (U14 H).elim
    · exact H
  have U18 : ¬(d13 = d16) := by
    rcases C55 with H | H
    · exact (H U17).elim
    · exact H
  have U19 : d03 ≤ d06 := by
    rcases C111 with H | H
    · exact (H U17).elim
    · exact H
  have U20 : d14 = d16 := by
    rcases C19 with H | H | H | H | H | H
    · exact (U0 H).elim
    · exact (U8 H).elim
    · exact (U15 H).elim
    · exact (U7 H).elim
    · exact (U18 H).elim
    · exact H
  have U21 : d04 ≤ d06 := by
    rcases C1927 with H | H | H
    · exact (H U6).elim
    · exact (H U19).elim
    · exact H
  rcases C64 with H | H
  · exact (H U20).elim
  · exact (H U21).elim
private theorem proofC11663 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C11 : d01 = d05 ∨ d02 = d05 ∨ d03 = d05) (C17 : d26 = d56 ∨ d26 = d46 ∨ d26 = d36) (C25 : d17 = d27 ∨ d17 = d37 ∨ d17 = d57 ∨ d27 = d37 ∨ d27 = d57 ∨ d37 = d57) (C37 : ¬(d01 = d05) ∨ ¬(d17 = d57)) (C39 : ¬(d26 = d36) ∨ ¬(d27 = d37)) (C45 : ¬(d26 = d46) ∨ ¬(d27 = d47)) (C70 : ¬(d26 = d56) ∨ ¬(d05 ≤ d02)) (C71 : ¬(d27 = d57) ∨ ¬(d05 ≤ d02)) (C76 : ¬(d37 = d57) ∨ ¬(d05 ≤ d03)) (C84 : ¬(d17 = d27) ∨ ¬(d16 ≤ d26)) (C85 : ¬(d17 = d37) ∨ ¬(d16 ≤ d36)) (C99 : ¬(d02 = d05) ∨ d02 ≤ d05) (C102 : ¬(d03 = d05) ∨ d03 ≤ d05) (C157 : ¬(d26 = d36) ∨ d36 ≤ d26) (C325 : d05 ≤ d06 ∨ d06 ≤ d05) (C2430 : ¬(d05 ≤ d06) ∨ ¬(d06 ≤ d03) ∨ d05 ≤ d03) (C2851 : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d05) ∨ d06 ≤ d05) (C5906 : ¬(d16 ≤ d36) ∨ ¬(d36 ≤ d26) ∨ d16 ≤ d26) (C11653 : d05 ≤ d02 ∨ d03 = d05) (C11655 : d06 ≤ d03) (C11661 : ¬(d02 ≤ d05) ∨ ¬(d27 = d47) ∨ d06 ≤ d05) : ¬(d16 ≤ d36) ∨ ¬(d27 = d47) ∨ d06 ≤ d05 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d16 ≤ d36 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : d27 = d47 := Classical.not_not.mp (fun h => hN (Or.inr (Or.inl h)))
  have N2 : ¬(d06 ≤ d05) := fun h => hN (Or.inr (Or.inr (h)))
  have U0 : d06 ≤ d03 := C11655
  have U1 : ¬(d03 ≤ d05) := by
    rcases C2851 with H | H | H
    · exact (H U0).elim
    · exact H
    · exact (N2 H).elim
  have U2 : ¬(d03 = d05) := by
    rcases C102 with H | H
    · exact H
    · exact (U1 H).elim
  have U3 : ¬(d02 ≤ d05) := by
    rcases C11661 with H | H | H
    · exact H
    · exact (H N1).elim
    · exact (N2 H).elim
  have U4 : ¬(d02 = d05) := by
    rcases C99 with H | H
    · exact H
    · exact (U3 H).elim
  have U5 : d01 = d05 := by
    rcases C11 with H | H | H
    · exact H
    · exact (U4 H).elim
    · exact (U2 H).elim
  have U6 : ¬(d17 = d57) := by
    rcases C37 with H | H
    · exact (H U5).elim
    · exact H
  have U7 : d05 ≤ d02 := by
    rcases C11653 with H | H
    · exact H
    · exact (U2 H).elim
  have U8 : ¬(d26 = d56) := by
    rcases C70 with H | H
    · exact H
    · exact (H U7).elim
  have U9 : ¬(d26 = d46) := by
    rcases C45 with H | H
    · exact H
    · exact (H N1).elim
  have U10 : d26 = d36 := by
    rcases C17 with H | H | H
    · exact (U8 H).elim
    · exact (U9 H).elim
    · exact H
  have U11 : d36 ≤ d26 := by
    rcases C157 with H | H
    · exact (H U10).elim
    · exact H
  have U12 : ¬(d27 = d37) := by
    rcases C39 with H | H
    · exact (H U10).elim
    · exact H
  have U13 : ¬(d27 = d57) := by
    rcases C71 with H | H
    · exact H
    · exact (H U7).elim
  have U14 : d05 ≤ d06 := by
    rcases C325 with H | H
    · exact H
    · exact (N2 H).elim
  have U15 : d05 ≤ d03 := by
    rcases C2430 with H | H | H
    · exact (H U14).elim
    · exact (H U0).elim
    · exact H
  have U16 : ¬(d37 = d57) := by
    rcases C76 with H | H
    · exact H
    · exact (H U15).elim
  have U17 : ¬(d17 = d37) := by
    rcases C85 with H | H
    · exact H
    · exact (H N0).elim
  have U18 : d16 ≤ d26 := by
    rcases C5906 with H | H | H
    · exact (H N0).elim
    · exact (H U11).elim
    · exact H
  have U19 : d17 = d27 := by
    rcases C25 with H | H | H | H | H | H
    · exact H
    · exact (U17 H).elim
    · exact (U6 H).elim
    · exact (U12 H).elim
    · exact (U13 H).elim
    · exact (U16 H).elim
  rcases C84 with H | H
  · exact (H U19).elim
  · exact (H U18).elim
private theorem proofC11664 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C11 : d01 = d05 ∨ d02 = d05 ∨ d03 = d05) (C16 : d16 = d56 ∨ d16 = d46 ∨ d16 = d36) (C36 : ¬(d01 = d05) ∨ ¬(d16 = d56)) (C99 : ¬(d02 = d05) ∨ d02 ≤ d05) (C102 : ¬(d03 = d05) ∨ d03 ≤ d05) (C144 : ¬(d16 = d46) ∨ d16 ≤ d46) (C147 : ¬(d16 = d36) ∨ d16 ≤ d36) (C2851 : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d05) ∨ d06 ≤ d05) (C11424 : ¬(d16 ≤ d46) ∨ d16 ≤ d36) (C11655 : d06 ≤ d03) (C11661 : ¬(d02 ≤ d05) ∨ ¬(d27 = d47) ∨ d06 ≤ d05) (C11663 : ¬(d16 ≤ d36) ∨ ¬(d27 = d47) ∨ d06 ≤ d05) : ¬(d27 = d47) ∨ d06 ≤ d05 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d27 = d47 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d06 ≤ d05) := fun h => hN (Or.inr (h))
  have U0 : d06 ≤ d03 := C11655
  have U1 : ¬(d03 ≤ d05) := by
    rcases C2851 with H | H | H
    · exact (H U0).elim
    · exact H
    · exact (N1 H).elim
  have U2 : ¬(d03 = d05) := by
    rcases C102 with H | H
    · exact H
    · exact (U1 H).elim
  have U3 : ¬(d02 ≤ d05) := by
    rcases C11661 with H | H | H
    · exact H
    · exact (H N0).elim
    · exact (N1 H).elim
  have U4 : ¬(d02 = d05) := by
    rcases C99 with H | H
    · exact H
    · exact (U3 H).elim
  have U5 : d01 = d05 := by
    rcases C11 with H | H | H
    · exact H
    · exact (U4 H).elim
    · exact (U2 H).elim
  have U6 : ¬(d16 ≤ d36) := by
    rcases C11663 with H | H | H
    · exact H
    · exact (H N0).elim
    · exact (N1 H).elim
  have U7 : ¬(d16 = d36) := by
    rcases C147 with H | H
    · exact H
    · exact (U6 H).elim
  have U8 : ¬(d16 ≤ d46) := by
    rcases C11424 with H | H
    · exact H
    · exact (U6 H).elim
  have U9 : ¬(d16 = d46) := by
    rcases C144 with H | H
    · exact H
    · exact (U8 H).elim
  have U10 : ¬(d16 = d56) := by
    rcases C36 with H | H
    · exact (H U5).elim
    · exact H
  rcases C16 with H | H | H
  · exact (U10 H).elim
  · exact (U9 H).elim
  · exact (U7 H).elim
private theorem proofC11665 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C17 : d26 = d56 ∨ d26 = d46 ∨ d26 = d36) (C39 : ¬(d26 = d36) ∨ ¬(d27 = d37)) (C86 : ¬(d27 = d37) ∨ ¬(d26 ≤ d36)) (C153 : ¬(d26 = d46) ∨ d26 ≤ d46) (C11465 : ¬(d26 ≤ d46) ∨ d26 ≤ d36) : ¬(d27 = d37) ∨ d26 = d56 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d27 = d37 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d26 = d56) := fun h => hN (Or.inr (h))
  have U0 : ¬(d26 = d36) := by
    rcases C39 with H | H
    · exact H
    · exact (H N0).elim
  have U1 : ¬(d26 ≤ d36) := by
    rcases C86 with H | H
    · exact (H N0).elim
    · exact H
  have U2 : d26 = d46 := by
    rcases C17 with H | H | H
    · exact (N1 H).elim
    · exact H
    · exact (U0 H).elim
  have U3 : ¬(d26 ≤ d46) := by
    rcases C11465 with H | H
    · exact H
    · exact (U1 H).elim
  rcases C153 with H | H
  · exact (H U2).elim
  · exact (U3 H).elim
private theorem proofC11666 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C27 : d27 = d37 ∨ d27 = d47 ∨ d27 = d57 ∨ d37 = d47 ∨ d37 = d57 ∨ d47 = d57) (C70 : ¬(d26 = d56) ∨ ¬(d05 ≤ d02)) (C71 : ¬(d27 = d57) ∨ ¬(d05 ≤ d02)) (C76 : ¬(d37 = d57) ∨ ¬(d05 ≤ d03)) (C79 : ¬(d47 = d57) ∨ ¬(d05 ≤ d04)) (C102 : ¬(d03 = d05) ∨ d03 ≤ d05) (C325 : d05 ≤ d06 ∨ d06 ≤ d05) (C2430 : ¬(d05 ≤ d06) ∨ ¬(d06 ≤ d03) ∨ d05 ≤ d03) (C2431 : ¬(d05 ≤ d06) ∨ ¬(d06 ≤ d04) ∨ d05 ≤ d04) (C2851 : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d05) ∨ d06 ≤ d05) (C11651 : ¬(d37 = d47)) (C11653 : d05 ≤ d02 ∨ d03 = d05) (C11654 : ¬(d06 ≤ d03) ∨ d27 = d47 ∨ d06 ≤ d04 ∨ d05 ≤ d04 ∨ d06 ≤ d05) (C11655 : d06 ≤ d03) (C11664 : ¬(d27 = d47) ∨ d06 ≤ d05) (C11665 : ¬(d27 = d37) ∨ d26 = d56) : d06 ≤ d05 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d06 ≤ d05) := fun h => hN (h)
  have U0 : ¬(d37 = d47) := C11651
  have U1 : d06 ≤ d03 := C11655
  have U2 : d05 ≤ d06 := by
    rcases C325 with H | H
    · exact H
    · exact (N0 H).elim
  have U3 : d05 ≤ d03 := by
    rcases C2430 with H | H | H
    · exact (H U2).elim
    · exact (H U1).elim
    · exact H
  have U4 : ¬(d03 ≤ d05) := by
    rcases C2851 with H | H | H
    · exact (H U1).elim
    · exact H
    · exact (N0 H).elim
  have U5 : ¬(d03 = d05) := by
    rcases C102 with H | H
    · exact H
    · exact (U4 H).elim
  have U6 : d05 ≤ d02 := by
    rcases C11653 with H | H
    · exact H
    · exact (U5 H).elim
  have U7 : ¬(d37 = d57) := by
    rcases C76 with H | H
    · exact H
    · exact (H U3).elim
  have U8 : ¬(d26 = d56) := by
    rcases C70 with H | H
    · exact H
    · exact (H U6).elim
  have U9 : ¬(d27 = d57) := by
    rcases C71 with H | H
    · exact H
    · exact (H U6).elim
  have U10 : ¬(d27 = d47) := by
    rcases C11664 with H | H
    · exact H
    · exact (N0 H).elim
  have U11 : ¬(d27 = d37) := by
    rcases C11665 with H | H
    · exact H
    · exact (U8 H).elim
  have U12 : d47 = d57 := by
    rcases C27 with H | H | H | H | H | H
    · exact (U11 H).elim
    · exact (U10 H).elim
    · exact (U9 H).elim
    · exact (U0 H).elim
    · exact (U7 H).elim
    · exact H
  have U13 : ¬(d05 ≤ d04) := by
    rcases C79 with H | H
    · exact (H U12).elim
    · exact H
  have U14 : ¬(d06 ≤ d04) := by
    rcases C2431 with H | H | H
    · exact (H U2).elim
    · exact H
    · exact (U13 H).elim
  rcases C11654 with H | H | H | H | H
  · exact (H U1).elim
  · exact (U10 H).elim
  · exact (U14 H).elim
  · exact (U13 H).elim
  · exact (N0 H).elim
private theorem proofC11667 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C82 : ¬(d57 = d67) ∨ ¬(d06 ≤ d05)) (C11666 : d06 ≤ d05) : ¬(d57 = d67) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d57 = d67 := Classical.not_not.mp (fun h => hN (h))
  have U0 : d06 ≤ d05 := C11666
  rcases C82 with H | H
  · exact (H N0).elim
  · exact (H U0).elim
private theorem proofC11670 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C12 : d01 = d06 ∨ d02 = d06 ∨ d03 = d06) (C20 : d12 = d13 ∨ d12 = d15 ∨ d12 = d16 ∨ d13 = d15 ∨ d13 = d16 ∨ d15 = d16) (C50 : ¬(d02 = d06) ∨ ¬(d27 = d67)) (C53 : ¬(d03 = d05) ∨ ¬(d13 = d15)) (C55 : ¬(d03 = d06) ∨ ¬(d13 = d16)) (C60 : ¬(d12 = d15) ∨ ¬(d02 ≤ d05)) (C61 : ¬(d12 = d16) ∨ ¬(d02 ≤ d06)) (C65 : ¬(d15 = d16) ∨ ¬(d05 ≤ d06)) (C72 : ¬(d27 = d67) ∨ ¬(d06 ≤ d02)) (C103 : ¬(d03 = d05) ∨ d05 ≤ d03) (C106 : ¬(d01 = d06) ∨ d06 ≤ d01) (C111 : ¬(d03 = d06) ∨ d03 ≤ d06) (C268 : d02 ≤ d06 ∨ d06 ≤ d02) (C1045 : ¬(d02 ≤ d06) ∨ ¬(d06 ≤ d05) ∨ d02 ≤ d05) (C2389 : ¬(d05 ≤ d03) ∨ ¬(d03 ≤ d06) ∨ d05 ≤ d06) (C2891 : ¬(d06 ≤ d05) ∨ ¬(d05 ≤ d02) ∨ d06 ≤ d02) (C11125 : ¬(d12 = d13)) (C11310 : ¬(d06 ≤ d01) ∨ d06 ≤ d02) (C11653 : d05 ≤ d02 ∨ d03 = d05) (C11666 : d06 ≤ d05) : ¬(d27 = d67) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d27 = d67 := Classical.not_not.mp (fun h => hN (h))
  have U0 : d06 ≤ d05 := C11666
  have U1 : ¬(d12 = d13) := C11125
  have U2 : ¬(d02 = d06) := by
    rcases C50 with H | H
    · exact H
    · exact (H N0).elim
  have U3 : ¬(d06 ≤ d02) := by
    rcases C72 with H | H
    · exact (H N0).elim
    · exact H
  have U4 : d02 ≤ d06 := by
    rcases C268 with H | H
    · exact H
    · exact (U3 H).elim
  have U5 : ¬(d06 ≤ d01) := by
    rcases C11310 with H | H
    · exact H
    · exact (U3 H).elim
  have U6 : ¬(d05 ≤ d02) := by
    rcases C2891 with H | H | H
    · exact (H U0).elim
    · exact H
    · exact (U3 H).elim
  have U7 : ¬(d12 = d16) := by
    rcases C61 with H | H
    · exact H
    · exact (H U4).elim
  have U8 : d02 ≤ d05 := by
    rcases C1045 with H | H | H
    · exact (H U4).elim
    · exact (H U0).elim
    · exact H
  have U9 : ¬(d01 = d06) := by
    rcases C106 with H | H
    · exact H
    · exact (U5 H).elim
  have U10 : d03 = d05 := by
    rcases C11653 with H | H
    · exact (U6 H).elim
    · exact H
  have U11 : ¬(d12 = d15) := by
    rcases C60 with H | H
    · exact H
    · exact (H U8).elim
  have U12 : d03 = d06 := by
    rcases C12 with H | H | H
    · exact (U9 H).elim
    · exact (U2 H).elim
    · exact H
  have U13 : ¬(d13 = d15) := by
    rcases C53 with H | H
    · exact (H U10).elim
    · exact H
  have U14 : d05 ≤ d03 := by
    rcases C103 with H | H
    · exact (H U10).elim
    · exact H
  have U15 : ¬(d13 = d16) := by
    rcases C55 with H | H
    · exact (H U12).elim
    · exact H
  have U16 : d03 ≤ d06 := by
    rcases C111 with H | H
    · exact (H U12).elim
    · exact H
  have U17 : d15 = d16 := by
    rcases C20 with H | H | H | H | H | H
    · exact (U1 H).elim
    · exact (U11 H).elim
    · exact (U7 H).elim
    · exact (U13 H).elim
    · exact (U15 H).elim
    · exact H
  have U18 : d05 ≤ d06 := by
    rcases C2389 with H | H | H
    · exact (H U14).elim
    · exact (H U16).elim
    · exact H
  rcases C65 with H | H
  · exact (H U17).elim
  · exact (H U18).elim
private theorem proofC11671 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C54 : ¬(d03 = d05) ∨ ¬(d37 = d57)) (C76 : ¬(d37 = d57) ∨ ¬(d05 ≤ d03)) (C11303 : ¬(d05 ≤ d02) ∨ d05 ≤ d03) (C11653 : d05 ≤ d02 ∨ d03 = d05) : ¬(d37 = d57) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d37 = d57 := Classical.not_not.mp (fun h => hN (h))
  have U0 : ¬(d03 = d05) := by
    rcases C54 with H | H
    · exact H
    · exact (H N0).elim
  have U1 : ¬(d05 ≤ d03) := by
    rcases C76 with H | H
    · exact (H N0).elim
    · exact H
  have U2 : d05 ≤ d02 := by
    rcases C11653 with H | H
    · exact H
    · exact (U0 H).elim
  rcases C11303 with H | H
  · exact (H U2).elim
  · exact (U1 H).elim
private theorem proofC11672 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C10 : d01 = d04 ∨ d02 = d04 ∨ d03 = d04) (C41 : ¬(d02 = d04) ∨ ¬(d26 = d46)) (C68 : ¬(d26 = d46) ∨ ¬(d04 ≤ d02)) (C88 : ¬(d01 = d04) ∨ d04 ≤ d01) (C11292 : ¬(d04 ≤ d01) ∨ d04 ≤ d02) : ¬(d26 = d46) ∨ d03 = d04 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d26 = d46 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d03 = d04) := fun h => hN (Or.inr (h))
  have U0 : ¬(d02 = d04) := by
    rcases C41 with H | H
    · exact H
    · exact (H N0).elim
  have U1 : ¬(d04 ≤ d02) := by
    rcases C68 with H | H
    · exact (H N0).elim
    · exact H
  have U2 : d01 = d04 := by
    rcases C10 with H | H | H
    · exact H
    · exact (U0 H).elim
    · exact (N1 H).elim
  have U3 : ¬(d04 ≤ d01) := by
    rcases C11292 with H | H
    · exact H
    · exact (U1 H).elim
  rcases C88 with H | H
  · exact (H U2).elim
  · exact (U3 H).elim
private theorem proofC11673 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C10 : d01 = d04 ∨ d02 = d04 ∨ d03 = d04) (C88 : ¬(d01 = d04) ∨ d04 ≤ d01) (C91 : ¬(d02 = d04) ∨ d04 ≤ d02) (C11292 : ¬(d04 ≤ d01) ∨ d04 ≤ d02) : d04 ≤ d02 ∨ d03 = d04 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d04 ≤ d02) := fun h => hN (Or.inl h)
  have N1 : ¬(d03 = d04) := fun h => hN (Or.inr (h))
  have U0 : ¬(d02 = d04) := by
    rcases C91 with H | H
    · exact H
    · exact (N0 H).elim
  have U1 : ¬(d04 ≤ d01) := by
    rcases C11292 with H | H
    · exact H
    · exact (N0 H).elim
  have U2 : d01 = d04 := by
    rcases C10 with H | H | H
    · exact H
    · exact (U0 H).elim
    · exact (N1 H).elim
  rcases C88 with H | H
  · exact (H U2).elim
  · exact (U1 H).elim
private theorem proofC11674 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C16 : d16 = d56 ∨ d16 = d46 ∨ d16 = d36) (C17 : d26 = d56 ∨ d26 = d46 ∨ d26 = d36) (C24 : d17 = d27 ∨ d17 = d37 ∨ d17 = d47 ∨ d27 = d37 ∨ d27 = d47 ∨ d37 = d47) (C28 : d27 = d37 ∨ d27 = d47 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d67 ∨ d47 = d67) (C29 : d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67) (C32 : ¬(d16 = d36) ∨ ¬(d17 = d37)) (C33 : ¬(d01 = d04) ∨ ¬(d16 = d46)) (C34 : ¬(d01 = d04) ∨ ¬(d17 = d47)) (C49 : ¬(d26 = d56) ∨ ¬(d27 = d57)) (C63 : ¬(d01 = d04) ∨ ¬(d16 ≤ d46)) (C80 : ¬(d47 = d67) ∨ ¬(d06 ≤ d04)) (C84 : ¬(d17 = d27) ∨ ¬(d16 ≤ d26)) (C93 : ¬(d03 = d04) ∨ d03 ≤ d04) (C141 : ¬(d16 = d56) ∨ d16 ≤ d56) (C147 : ¬(d16 = d36) ∨ d16 ≤ d36) (C157 : ¬(d26 = d36) ∨ d36 ≤ d26) (C2850 : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d04) ∨ d06 ≤ d04) (C5906 : ¬(d16 ≤ d36) ∨ ¬(d36 ≤ d26) ∨ d16 ≤ d26) (C11426 : ¬(d16 ≤ d56) ∨ d16 ≤ d46) (C11651 : ¬(d37 = d47)) (C11655 : d06 ≤ d03) (C11660 : ¬(d37 = d67)) (C11667 : ¬(d57 = d67)) (C11670 : ¬(d27 = d67)) (C11671 : ¬(d37 = d57)) (C11672 : ¬(d26 = d46) ∨ d03 = d04) : ¬(d01 = d04) ∨ d27 = d37 ∨ d27 = d47 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d01 = d04 := Classical.not_not.mp (fun h => hN (Or.inl h))
  have N1 : ¬(d27 = d37) := fun h => hN (Or.inr (Or.inl h))
  have N2 : ¬(d27 = d47) := fun h => hN (Or.inr (Or.inr (h)))
  have U0 : d06 ≤ d03 := C11655
  have U1 : ¬(d57 = d67) := C11667
  have U2 : ¬(d27 = d67) := C11670
  have U3 : ¬(d37 = d67) := C11660
  have U4 : ¬(d37 = d57) := C11671
  have U5 : ¬(d37 = d47) := C11651
  have U6 : d27 = d57 := by
    rcases C29 with H | H | H | H | H | H
    · exact (N1 H).elim
    · exact H
    · exact (U2 H).elim
    · exact (U4 H).elim
    · exact (U3 H).elim
    · exact (U1 H).elim
  have U7 : ¬(d26 = d56) := by
    rcases C49 with H | H
    · exact H
    · exact (H U6).elim
  have U8 : d47 = d67 := by
    rcases C28 with H | H | H | H | H | H
    · exact (N1 H).elim
    · exact (N2 H).elim
    · exact (U2 H).elim
    · exact (U5 H).elim
    · exact (U3 H).elim
    · exact H
  have U9 : ¬(d06 ≤ d04) := by
    rcases C80 with H | H
    · exact (H U8).elim
    · exact H
  have U10 : ¬(d03 ≤ d04) := by
    rcases C2850 with H | H | H
    · exact (H U0).elim
    · exact H
    · exact (U9 H).elim
  have U11 : ¬(d03 = d04) := by
    rcases C93 with H | H
    · exact H
    · exact (U10 H).elim
  have U12 : ¬(d26 = d46) := by
    rcases C11672 with H | H
    · exact H
    · exact (U11 H).elim
  have U13 : d26 = d36 := by
    rcases C17 with H | H | H
    · exact (U7 H).elim
    · exact (U12 H).elim
    · exact H
  have U14 : d36 ≤ d26 := by
    rcases C157 with H | H
    · exact (H U13).elim
    · exact H
  have U15 : ¬(d16 = d46) := by
    rcases C33 with H | H
    · exact (H N0).elim
    · exact H
  have U16 : ¬(d17 = d47) := by
    rcases C34 with H | H
    · exact (H N0).elim
    · exact H
  have U17 : ¬(d16 ≤ d46) := by
    rcases C63 with H | H
    · exact (H N0).elim
    · exact H
  have U18 : ¬(d16 ≤ d56) := by
    rcases C11426 with H | H
    · exact H
    · exact (U17 H).elim
  have U19 : ¬(d16 = d56) := by
    rcases C141 with H | H
    · exact H
    · exact (U18 H).elim
  have U20 : d16 = d36 := by
    rcases C16 with H | H | H
    · exact (U19 H).elim
    · exact (U15 H).elim
    · exact H
  have U21 : ¬(d17 = d37) := by
    rcases C32 with H | H
    · exact (H U20).elim
    · exact H
  have U22 : d16 ≤ d36 := by
    rcases C147 with H | H
    · exact (H U20).elim
    · exact H
  have U23 : d17 = d27 := by
    rcases C24 with H | H | H | H | H | H
    · exact H
    · exact (U21 H).elim
    · exact (U16 H).elim
    · exact (N1 H).elim
    · exact (N2 H).elim
    · exact (U5 H).elim
  have U24 : d16 ≤ d26 := by
    rcases C5906 with H | H | H
    · exact (H U22).elim
    · exact (H U14).elim
    · exact H
  rcases C84 with H | H
  · exact (H U23).elim
  · exact (H U24).elim
private theorem proofC11675 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C10 : d01 = d04 ∨ d02 = d04 ∨ d03 = d04) (C12 : d01 = d06 ∨ d02 = d06 ∨ d03 = d06) (C21 : d12 = d14 ∨ d12 = d15 ∨ d12 = d16 ∨ d14 = d15 ∨ d14 = d16 ∨ d15 = d16) (C28 : d27 = d37 ∨ d27 = d47 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d67 ∨ d47 = d67) (C29 : d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67) (C40 : ¬(d02 = d04) ∨ ¬(d12 = d14)) (C60 : ¬(d12 = d15) ∨ ¬(d02 ≤ d05)) (C61 : ¬(d12 = d16) ∨ ¬(d02 ≤ d06)) (C62 : ¬(d14 = d15) ∨ ¬(d04 ≤ d05)) (C64 : ¬(d14 = d16) ∨ ¬(d04 ≤ d06)) (C65 : ¬(d15 = d16) ∨ ¬(d05 ≤ d06)) (C71 : ¬(d27 = d57) ∨ ¬(d05 ≤ d02)) (C80 : ¬(d47 = d67) ∨ ¬(d06 ≤ d04)) (C90 : ¬(d02 = d04) ∨ d02 ≤ d04) (C93 : ¬(d03 = d04) ∨ d03 ≤ d04) (C103 : ¬(d03 = d05) ∨ d05 ≤ d03) (C106 : ¬(d01 = d06) ∨ d06 ≤ d01) (C109 : ¬(d02 = d06) ∨ d06 ≤ d02) (C111 : ¬(d03 = d06) ∨ d03 ≤ d06) (C267 : d02 ≤ d05 ∨ d05 ≤ d02) (C307 : d04 ≤ d06 ∨ d06 ≤ d04) (C1003 : ¬(d02 ≤ d04) ∨ ¬(d04 ≤ d06) ∨ d02 ≤ d06) (C1969 : ¬(d04 ≤ d06) ∨ ¬(d06 ≤ d05) ∨ d04 ≤ d05) (C2389 : ¬(d05 ≤ d03) ∨ ¬(d03 ≤ d06) ∨ d05 ≤ d06) (C2808 : ¬(d06 ≤ d01) ∨ ¬(d01 ≤ d04) ∨ d06 ≤ d04) (C2829 : ¬(d06 ≤ d02) ∨ ¬(d02 ≤ d04) ∨ d06 ≤ d04) (C2850 : ¬(d06 ≤ d03) ∨ ¬(d03 ≤ d04) ∨ d06 ≤ d04) (C11132 : ¬(d02 ≤ d04) ∨ d01 ≤ d04) (C11651 : ¬(d37 = d47)) (C11653 : d05 ≤ d02 ∨ d03 = d05) (C11655 : d06 ≤ d03) (C11660 : ¬(d37 = d67)) (C11666 : d06 ≤ d05) (C11667 : ¬(d57 = d67)) (C11670 : ¬(d27 = d67)) (C11671 : ¬(d37 = d57)) (C11674 : ¬(d01 = d04) ∨ d27 = d37 ∨ d27 = d47) : d27 = d37 ∨ d27 = d47 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d27 = d37) := fun h => hN (Or.inl h)
  have N1 : ¬(d27 = d47) := fun h => hN (Or.inr (h))
  have U0 : d06 ≤ d05 := C11666
  have U1 : d06 ≤ d03 := C11655
  have U2 : ¬(d57 = d67) := C11667
  have U3 : ¬(d27 = d67) := C11670
  have U4 : ¬(d37 = d67) := C11660
  have U5 : ¬(d37 = d57) := C11671
  have U6 : ¬(d37 = d47) := C11651
  have U7 : d47 = d67 := by
    rcases C28 with H | H | H | H | H | H
    · exact (N0 H).elim
    · exact (N1 H).elim
    · exact (U3 H).elim
    · exact (U6 H).elim
    · exact (U4 H).elim
    · exact H
  have U8 : d27 = d57 := by
    rcases C29 with H | H | H | H | H | H
    · exact (N0 H).elim
    · exact H
    · exact (U3 H).elim
    · exact (U5 H).elim
    · exact (U4 H).elim
    · exact (U2 H).elim
  have U9 : ¬(d06 ≤ d04) := by
    rcases C80 with H | H
    · exact (H U7).elim
    · exact H
  have U10 : ¬(d05 ≤ d02) := by
    rcases C71 with H | H
    · exact (H U8).elim
    · exact H
  have U11 : d04 ≤ d06 := by
    rcases C307 with H | H
    · exact H
    · exact (U9 H).elim
  have U12 : ¬(d03 ≤ d04) := by
    rcases C2850 with H | H | H
    · exact (H U1).elim
    · exact H
    · exact (U9 H).elim
  have U13 : d02 ≤ d05 := by
    rcases C267 with H | H
    · exact H
    · exact (U10 H).elim
  have U14 : d03 = d05 := by
    rcases C11653 with H | H
    · exact (U10 H).elim
    · exact H
  have U15 : ¬(d14 = d16) := by
    rcases C64 with H | H
    · exact H
    · exact (H U11).elim
  have U16 : d04 ≤ d05 := by
    rcases C1969 with H | H | H
    · exact (H U11).elim
    · exact (H U0).elim
    · exact H
  have U17 : ¬(d03 = d04) := by
    rcases C93 with H | H
    · exact H
    · exact (U12 H).elim
  have U18 : ¬(d12 = d15) := by
    rcases C60 with H | H
    · exact H
    · exact (H U13).elim
  have U19 : d05 ≤ d03 := by
    rcases C103 with H | H
    · exact (H U14).elim
    · exact H
  have U20 : ¬(d14 = d15) := by
    rcases C62 with H | H
    · exact H
    · exact (H U16).elim
  have U21 : ¬(d01 = d04) := by
    rcases C11674 with H | H | H
    · exact H
    · exact (N0 H).elim
    · exact (N1 H).elim
  have U22 : d02 = d04 := by
    rcases C10 with H | H | H
    · exact (U21 H).elim
    · exact H
    · exact (U17 H).elim
  have U23 : ¬(d12 = d14) := by
    rcases C40 with H | H
    · exact (H U22).elim
    · exact H
  have U24 : d02 ≤ d04 := by
    rcases C90 with H | H
    · exact (H U22).elim
    · exact H
  have U25 : d01 ≤ d04 := by
    rcases C11132 with H | H
    · exact (H U24).elim
    · exact H
  have U26 : ¬(d06 ≤ d02) := by
    rcases C2829 with H | H | H
    · exact H
    · exact (H U24).elim
    · exact (U9 H).elim
  have U27 : d02 ≤ d06 := by
    rcases C1003 with H | H | H
    · exact (H U24).elim
    · exact (H U11).elim
    · exact H
  have U28 : ¬(d06 ≤ d01) := by
    rcases C2808 with H | H | H
    · exact H
    · exact (H U25).elim
    · exact (U9 H).elim
  have U29 : ¬(d02 = d06) := by
    rcases C109 with H | H
    · exact H
    · exact (U26 H).elim
  have U30 : ¬(d12 = d16) := by
    rcases C61 with H | H
    · exact H
    · exact (H U27).elim
  have U31 : ¬(d01 = d06) := by
    rcases C106 with H | H
    · exact H
    · exact (U28 H).elim
  have U32 : d03 = d06 := by
    rcases C12 with H | H | H
    · exact (U31 H).elim
    · exact (U29 H).elim
    · exact H
  have U33 : d15 = d16 := by
    rcases C21 with H | H | H | H | H | H
    · exact (U23 H).elim
    · exact (U18 H).elim
    · exact (U30 H).elim
    · exact (U20 H).elim
    · exact (U15 H).elim
    · exact H
  have U34 : d03 ≤ d06 := by
    rcases C111 with H | H
    · exact (H U32).elim
    · exact H
  have U35 : ¬(d05 ≤ d06) := by
    rcases C65 with H | H
    · exact (H U33).elim
    · exact H
  rcases C2389 with H | H | H
  · exact (H U19).elim
  · exact (H U34).elim
  · exact (U35 H).elim
private theorem proofC11676 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C86 : ¬(d27 = d37) ∨ ¬(d26 ≤ d36)) (C150 : ¬(d26 = d56) ∨ d26 ≤ d56) (C11466 : ¬(d26 ≤ d56) ∨ d26 ≤ d36) (C11665 : ¬(d27 = d37) ∨ d26 = d56) : ¬(d27 = d37) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d27 = d37 := Classical.not_not.mp (fun h => hN (h))
  have U0 : ¬(d26 ≤ d36) := by
    rcases C86 with H | H
    · exact (H N0).elim
    · exact H
  have U1 : d26 = d56 := by
    rcases C11665 with H | H
    · exact (H N0).elim
    · exact H
  have U2 : ¬(d26 ≤ d56) := by
    rcases C11466 with H | H
    · exact H
    · exact (U0 H).elim
  rcases C150 with H | H
  · exact (H U1).elim
  · exact (U2 H).elim
private theorem proofC11677 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C11675 : d27 = d37 ∨ d27 = d47) (C11676 : ¬(d27 = d37)) : d27 = d47 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d27 = d47) := fun h => hN (h)
  have U0 : ¬(d27 = d37) := C11676
  rcases C11675 with H | H
  · exact (U0 H).elim
  · exact (N0 H).elim
private theorem proofC11678 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C29 : d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67) (C11660 : ¬(d37 = d67)) (C11667 : ¬(d57 = d67)) (C11670 : ¬(d27 = d67)) (C11671 : ¬(d37 = d57)) (C11676 : ¬(d27 = d37)) : d27 = d57 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d27 = d57) := fun h => hN (h)
  have U0 : ¬(d27 = d37) := C11676
  have U1 : ¬(d57 = d67) := C11667
  have U2 : ¬(d27 = d67) := C11670
  have U3 : ¬(d37 = d67) := C11660
  have U4 : ¬(d37 = d57) := C11671
  rcases C29 with H | H | H | H | H | H
  · exact (U0 H).elim
  · exact (N0 H).elim
  · exact (U2 H).elim
  · exact (U4 H).elim
  · exact (U3 H).elim
  · exact (U1 H).elim
private theorem proofC11682 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C69 : ¬(d27 = d47) ∨ ¬(d04 ≤ d02)) (C11677 : d27 = d47) : ¬(d04 ≤ d02) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d04 ≤ d02 := Classical.not_not.mp (fun h => hN (h))
  have U0 : d27 = d47 := C11677
  rcases C69 with H | H
  · exact (H U0).elim
  · exact (H N0).elim
private theorem proofC11683 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C201 : ¬(d27 = d47) ∨ d27 ≤ d47) (C11677 : d27 = d47) : d27 ≤ d47 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d27 ≤ d47) := fun h => hN (h)
  have U0 : d27 = d47 := C11677
  rcases C201 with H | H
  · exact (H U0).elim
  · exact (N0 H).elim
private theorem proofC11684 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C202 : ¬(d27 = d47) ∨ d47 ≤ d27) (C11677 : d27 = d47) : d47 ≤ d27 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d47 ≤ d27) := fun h => hN (h)
  have U0 : d27 = d47 := C11677
  rcases C202 with H | H
  · exact (H U0).elim
  · exact (N0 H).elim
private theorem proofC11688 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C71 : ¬(d27 = d57) ∨ ¬(d05 ≤ d02)) (C11678 : d27 = d57) : ¬(d05 ≤ d02) := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : d05 ≤ d02 := Classical.not_not.mp (fun h => hN (h))
  have U0 : d27 = d57 := C11678
  rcases C71 with H | H
  · exact (H U0).elim
  · exact (H N0).elim
private theorem proofC11689 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C228 : ¬(d27 = d57) ∨ d27 ≤ d57) (C11678 : d27 = d57) : d27 ≤ d57 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d27 ≤ d57) := fun h => hN (h)
  have U0 : d27 = d57 := C11678
  rcases C228 with H | H
  · exact (H U0).elim
  · exact (N0 H).elim
private theorem proofC11690 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C229 : ¬(d27 = d57) ∨ d57 ≤ d27) (C11678 : d27 = d57) : d57 ≤ d27 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d57 ≤ d27) := fun h => hN (h)
  have U0 : d27 = d57 := C11678
  rcases C229 with H | H
  · exact (H U0).elim
  · exact (N0 H).elim
private theorem proofC11694 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C11673 : d04 ≤ d02 ∨ d03 = d04) (C11682 : ¬(d04 ≤ d02)) : d03 = d04 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d03 = d04) := fun h => hN (h)
  have U0 : ¬(d04 ≤ d02) := C11682
  rcases C11673 with H | H
  · exact (U0 H).elim
  · exact (N0 H).elim
private theorem proofC11698 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C11653 : d05 ≤ d02 ∨ d03 = d05) (C11688 : ¬(d05 ≤ d02)) : d03 = d05 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d03 = d05) := fun h => hN (h)
  have U0 : ¬(d05 ≤ d02) := C11688
  rcases C11653 with H | H
  · exact (U0 H).elim
  · exact (N0 H).elim
private theorem proofC11699 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C9608 : ¬(d47 ≤ d27) ∨ ¬(d27 ≤ d57) ∨ d47 ≤ d57) (C11684 : d47 ≤ d27) (C11689 : d27 ≤ d57) : d47 ≤ d57 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d47 ≤ d57) := fun h => hN (h)
  have U0 : d27 ≤ d57 := C11689
  have U1 : d47 ≤ d27 := C11684
  rcases C9608 with H | H | H
  · exact (H U1).elim
  · exact (H U0).elim
  · exact (N0 H).elim
private theorem proofC11700 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C10531 : ¬(d57 ≤ d27) ∨ ¬(d27 ≤ d47) ∨ d57 ≤ d47) (C11683 : d27 ≤ d47) (C11690 : d57 ≤ d27) : d57 ≤ d47 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d57 ≤ d47) := fun h => hN (h)
  have U0 : d57 ≤ d27 := C11690
  have U1 : d27 ≤ d47 := C11683
  rcases C10531 with H | H | H
  · exact (H U0).elim
  · exact (H U1).elim
  · exact (N0 H).elim
private theorem proofC11706 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C93 : ¬(d03 = d04) ∨ d03 ≤ d04) (C11694 : d03 = d04) : d03 ≤ d04 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d03 ≤ d04) := fun h => hN (h)
  have U0 : d03 = d04 := C11694
  rcases C93 with H | H
  · exact (H U0).elim
  · exact (N0 H).elim
private theorem proofC11714 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C103 : ¬(d03 = d05) ∨ d05 ≤ d03) (C11698 : d03 = d05) : d05 ≤ d03 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d05 ≤ d03) := fun h => hN (h)
  have U0 : d03 = d05 := C11698
  rcases C103 with H | H
  · exact (H U0).elim
  · exact (N0 H).elim
private theorem proofC11715 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C215 : ¬(d47 ≤ d57) ∨ ¬(d57 ≤ d47) ∨ d47 = d57) (C11699 : d47 ≤ d57) (C11700 : d57 ≤ d47) : d47 = d57 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d47 = d57) := fun h => hN (h)
  have U0 : d47 ≤ d57 := C11699
  have U1 : d57 ≤ d47 := C11700
  rcases C215 with H | H | H
  · exact (H U0).elim
  · exact (H U1).elim
  · exact (N0 H).elim
private theorem proofC11734 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C2388 : ¬(d05 ≤ d03) ∨ ¬(d03 ≤ d04) ∨ d05 ≤ d04) (C11706 : d03 ≤ d04) (C11714 : d05 ≤ d03) : d05 ≤ d04 := by
  classical
  apply Classical.byContradiction
  intro hN
  have N0 : ¬(d05 ≤ d04) := fun h => hN (h)
  have U0 : d05 ≤ d03 := C11714
  have U1 : d03 ≤ d04 := C11706
  rcases C2388 with H | H | H
  · exact (H U0).elim
  · exact (H U1).elim
  · exact (N0 H).elim
private theorem proofC11735 {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α) (C79 : ¬(d47 = d57) ∨ ¬(d05 ≤ d04)) (C11715 : d47 = d57) (C11734 : d05 ≤ d04) : False := by
  classical
  have U0 : d47 = d57 := C11715
  have U1 : d05 ≤ d04 := C11734
  rcases C79 with H | H
  · exact (H U0).elim
  · exact (H U1).elim
theorem noOctagonOrders {α : Type*} [LinearOrder α] (d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 : α)
  (h0 : d01 < d02)
  (h2 : d01 < d03)
  (h3 : d13 < d03)
  (h4 : d02 < d03)
  (h5 : d23 < d03)
  (h11 : d46 < d36)
  (h13 : d56 < d36)
  (h15 : d56 < d46)
  (h17 : d07 < d06)
  (h18 : d04 = d01 ∨ d04 = d02 ∨ d04 = d03)
  (h19 : d05 = d01 ∨ d05 = d02 ∨ d05 = d03)
  (h20 : d06 = d01 ∨ d06 = d02 ∨ d06 = d03)
  (h21 : d07 = d01 ∨ d07 = d02 ∨ d07 = d03)
  (h24 : d36 = d23 ∨ d36 = d13 ∨ d36 = d03)
  (h26 : d06 = d56 ∨ d06 = d46 ∨ d06 = d36)
  (h27 : d16 = d56 ∨ d16 = d46 ∨ d16 = d36)
  (h28 : d26 = d56 ∨ d26 = d46 ∨ d26 = d36)
  (h50 : d12 = d13 ∨ d12 = d14 ∨ d12 = d15 ∨ d13 = d14 ∨ d13 = d15 ∨ d14 = d15)
  (h51 : d12 = d13 ∨ d12 = d14 ∨ d12 = d16 ∨ d13 = d14 ∨ d13 = d16 ∨ d14 = d16)
  (h53 : d12 = d13 ∨ d12 = d15 ∨ d12 = d16 ∨ d13 = d15 ∨ d13 = d16 ∨ d15 = d16)
  (h56 : d12 = d14 ∨ d12 = d15 ∨ d12 = d16 ∨ d14 = d15 ∨ d14 = d16 ∨ d15 = d16)
  (h75 : d07 = d27 ∨ d07 = d37 ∨ d07 = d47 ∨ d27 = d37 ∨ d27 = d47 ∨ d37 = d47)
  (h81 : d07 = d37 ∨ d07 = d47 ∨ d07 = d57 ∨ d37 = d47 ∨ d37 = d57 ∨ d47 = d57)
  (h85 : d17 = d27 ∨ d17 = d37 ∨ d17 = d47 ∨ d27 = d37 ∨ d27 = d47 ∨ d37 = d47)
  (h86 : d17 = d27 ∨ d17 = d37 ∨ d17 = d57 ∨ d27 = d37 ∨ d27 = d57 ∨ d37 = d57)
  (h91 : d17 = d37 ∨ d17 = d47 ∨ d17 = d57 ∨ d37 = d47 ∨ d37 = d57 ∨ d47 = d57)
  (h95 : d27 = d37 ∨ d27 = d47 ∨ d27 = d57 ∨ d37 = d47 ∨ d37 = d57 ∨ d47 = d57)
  (h96 : d27 = d37 ∨ d27 = d47 ∨ d27 = d67 ∨ d37 = d47 ∨ d37 = d67 ∨ d47 = d67)
  (h97 : d27 = d37 ∨ d27 = d57 ∨ d27 = d67 ∨ d37 = d57 ∨ d37 = d67 ∨ d57 = d67)
  (h99 : d37 = d47 ∨ d37 = d57 ∨ d37 = d67 ∨ d47 = d57 ∨ d47 = d67 ∨ d57 = d67)
  (h144 : ¬(d06 = d56 ∧ d07 = d57))
  (h194 : ¬(d16 = d36 ∧ d17 = d37))
  (h197 : ¬(d01 = d04 ∧ d16 = d46))
  (h198 : ¬(d01 = d04 ∧ d17 = d47))
  (h201 : ¬(d16 = d46 ∧ d17 = d47))
  (h205 : ¬(d01 = d05 ∧ d16 = d56))
  (h206 : ¬(d01 = d05 ∧ d17 = d57))
  (h232 : ¬(d12 = d13 ∧ d26 = d36))
  (h239 : ¬(d26 = d36 ∧ d27 = d37))
  (h240 : ¬(d02 = d04 ∧ d12 = d14))
  (h242 : ¬(d02 = d04 ∧ d26 = d46))
  (h243 : ¬(d02 = d04 ∧ d27 = d47))
  (h245 : ¬(d12 = d14 ∧ d26 = d46))
  (h246 : ¬(d12 = d14 ∧ d27 = d47))
  (h249 : ¬(d26 = d46 ∧ d27 = d47))
  (h251 : ¬(d02 = d05 ∧ d12 = d15))
  (h252 : ¬(d02 = d05 ∧ d26 = d56))
  (h253 : ¬(d02 = d05 ∧ d27 = d57))
  (h256 : ¬(d26 = d56 ∧ d27 = d57))
  (h261 : ¬(d02 = d06 ∧ d27 = d67))
  (h270 : ¬(d03 = d04 ∧ d13 = d14))
  (h274 : ¬(d03 = d04 ∧ d37 = d47))
  (h285 : ¬(d03 = d05 ∧ d13 = d15))
  (h288 : ¬(d03 = d05 ∧ d37 = d57))
  (h296 : ¬(d03 = d06 ∧ d13 = d16))
  (h298 : ¬(d03 = d06 ∧ d37 = d67))
  (h316 : ¬(d14 = d15 ∧ d47 = d57))
  (h391 : d13 = d12 → d03 < d02)
  (h403 : d14 = d12 → d04 < d02)
  (h415 : d15 = d12 → d05 < d02)
  (h427 : d16 = d12 → d06 < d02)
  (h499 : d15 = d14 → d05 < d04)
  (h502 : d04 = d01 → d46 < d16)
  (h511 : d16 = d14 → d06 < d04)
  (h535 : d16 = d15 → d06 < d05)
  (h620 : ¬(d04 ≤ d02 ∧ d26 ≤ d46))
  (h622 : d04 = d02 → d46 < d26)
  (h625 : d26 = d46 → d02 < d04)
  (h637 : d27 = d47 → d02 < d04)
  (h649 : d26 = d56 → d02 < d05)
  (h661 : d27 = d57 → d02 < d05)
  (h673 : d27 = d67 → d02 < d06)
  (h678 : d27 = d07 → d26 < d06)
  (h693 : ¬(d04 ≤ d46 ∧ d36 ≤ d03))
  (h709 : d37 = d47 → d03 < d04)
  (h733 : d37 = d57 → d03 < d05)
  (h745 : d37 = d67 → d03 < d06)
  (h750 : d37 = d07 → d36 < d06)
  (h769 : d47 = d57 → d04 < d05)
  (h781 : d47 = d67 → d04 < d06)
  (h786 : d47 = d07 → d46 < d06)
  (h793 : d57 = d67 → d05 < d06)
  (h862 : d14 = d12 → d46 < d26)
  (h918 : d27 = d17 → d26 < d16)
  (h990 : d37 = d17 → d36 < d16)
  (h1110 : d37 = d27 → d36 < d26)
  : False := by
  have C1 := proofC1 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h0
  have C2 := proofC2 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h2
  have C4 := proofC4 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h4
  have C6 := proofC6 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h11
  have C7 := proofC7 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h13
  have C8 := proofC8 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h15
  have C10 := proofC10 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h18
  have C11 := proofC11 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h19
  have C12 := proofC12 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h20
  have C16 := proofC16 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h27
  have C17 := proofC17 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h28
  have C19 := proofC19 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h51
  have C20 := proofC20 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h53
  have C21 := proofC21 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h56
  have C24 := proofC24 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h85
  have C25 := proofC25 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h86
  have C27 := proofC27 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h95
  have C28 := proofC28 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h96
  have C29 := proofC29 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h97
  have C32 := proofC32 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h194
  have C33 := proofC33 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h197
  have C34 := proofC34 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h198
  have C36 := proofC36 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h205
  have C37 := proofC37 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h206
  have C39 := proofC39 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h239
  have C40 := proofC40 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h240
  have C41 := proofC41 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h242
  have C42 := proofC42 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h243
  have C44 := proofC44 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h246
  have C45 := proofC45 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h249
  have C49 := proofC49 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h256
  have C50 := proofC50 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h261
  have C51 := proofC51 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h270
  have C52 := proofC52 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h274
  have C53 := proofC53 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h285
  have C54 := proofC54 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h288
  have C55 := proofC55 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h296
  have C58 := proofC58 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h391
  have C60 := proofC60 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h415
  have C61 := proofC61 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h427
  have C62 := proofC62 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h499
  have C63 := proofC63 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h502
  have C64 := proofC64 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h511
  have C65 := proofC65 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h535
  have C68 := proofC68 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h625
  have C69 := proofC69 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h637
  have C70 := proofC70 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h649
  have C71 := proofC71 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h661
  have C72 := proofC72 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h673
  have C75 := proofC75 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h709
  have C76 := proofC76 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h733
  have C77 := proofC77 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h745
  have C79 := proofC79 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h769
  have C80 := proofC80 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h781
  have C82 := proofC82 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h793
  have C84 := proofC84 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h918
  have C85 := proofC85 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h990
  have C86 := proofC86 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 h1110
  have C88 := proofC88 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C90 := proofC90 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C91 := proofC91 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C93 := proofC93 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C94 := proofC94 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C97 := proofC97 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C99 := proofC99 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C100 := proofC100 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C102 := proofC102 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C103 := proofC103 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C106 := proofC106 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C109 := proofC109 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C111 := proofC111 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C112 := proofC112 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C141 := proofC141 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C144 := proofC144 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C147 := proofC147 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C150 := proofC150 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C153 := proofC153 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C157 := proofC157 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C201 := proofC201 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C202 := proofC202 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C215 := proofC215 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C228 := proofC228 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C229 := proofC229 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C243 := proofC243 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C244 := proofC244 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C265 := proofC265 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C267 := proofC267 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C268 := proofC268 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C306 := proofC306 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C307 := proofC307 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C325 := proofC325 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C476 := proofC476 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C478 := proofC478 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C487 := proofC487 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C497 := proofC497 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C498 := proofC498 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1003 := proofC1003 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1024 := proofC1024 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1045 := proofC1045 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1882 := proofC1882 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1883 := proofC1883 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1904 := proofC1904 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1927 := proofC1927 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1946 := proofC1946 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C1969 := proofC1969 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2344 := proofC2344 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2366 := proofC2366 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2367 := proofC2367 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2388 := proofC2388 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2389 := proofC2389 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2430 := proofC2430 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2431 := proofC2431 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2806 := proofC2806 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2807 := proofC2807 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2808 := proofC2808 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2809 := proofC2809 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2828 := proofC2828 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2829 := proofC2829 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2830 := proofC2830 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2850 := proofC2850 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2851 := proofC2851 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C2891 := proofC2891 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C5906 := proofC5906 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C5950 := proofC5950 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C5994 := proofC5994 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C7336 := proofC7336 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C7378 := proofC7378 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C9608 := proofC9608 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C10531 := proofC10531 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 
  have C11122 := proofC11122 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C1 C243
  have C11123 := proofC11123 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C2 C244
  have C11124 := proofC11124 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C4 C265
  have C11125 := proofC11125 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C58 C11124
  have C11129 := proofC11129 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C6 C476
  have C11130 := proofC11130 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C7 C478
  have C11131 := proofC11131 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C8 C487
  have C11132 := proofC11132 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C497 C11122
  have C11133 := proofC11133 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C498 C11122
  have C11292 := proofC11292 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C1882 C11122
  have C11293 := proofC11293 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C1883 C11123
  have C11294 := proofC11294 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C1904 C11124
  have C11301 := proofC11301 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C2344 C11122
  have C11303 := proofC11303 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C2366 C11124
  have C11310 := proofC11310 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C2806 C11122
  have C11311 := proofC11311 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C2807 C11123
  have C11313 := proofC11313 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C2828 C11124
  have C11424 := proofC11424 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C5950 C11129
  have C11426 := proofC11426 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C5994 C11131
  have C11465 := proofC11465 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C7336 C11129
  have C11466 := proofC11466 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C7378 C11130
  have C11651 := proofC11651 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C10 C52 C75 C88 C91 C11293 C11294
  have C11653 := proofC11653 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C11 C97 C100 C11301
  have C11654 := proofC11654 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C10 C16 C17 C24 C32 C33 C34 C39 C63 C68 C70 C84 C90 C93 C102 C141 C147 C157 C306 C1946 C2367 C2850 C2851 C5906 C11426 C11651 C11653
  have C11655 := proofC11655 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C12 C106 C109 C112 C11311 C11313
  have C11660 := proofC11660 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C77 C11655
  have C11661 := proofC11661 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C10 C12 C19 C42 C44 C51 C55 C61 C64 C69 C88 C94 C106 C109 C111 C325 C1024 C1927 C2809 C2830 C11125 C11133 C11292
  have C11663 := proofC11663 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C11 C17 C25 C37 C39 C45 C70 C71 C76 C84 C85 C99 C102 C157 C325 C2430 C2851 C5906 C11653 C11655 C11661
  have C11664 := proofC11664 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C11 C16 C36 C99 C102 C144 C147 C2851 C11424 C11655 C11661 C11663
  have C11665 := proofC11665 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C17 C39 C86 C153 C11465
  have C11666 := proofC11666 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C27 C70 C71 C76 C79 C102 C325 C2430 C2431 C2851 C11651 C11653 C11654 C11655 C11664 C11665
  have C11667 := proofC11667 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C82 C11666
  have C11670 := proofC11670 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C12 C20 C50 C53 C55 C60 C61 C65 C72 C103 C106 C111 C268 C1045 C2389 C2891 C11125 C11310 C11653 C11666
  have C11671 := proofC11671 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C54 C76 C11303 C11653
  have C11672 := proofC11672 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C10 C41 C68 C88 C11292
  have C11673 := proofC11673 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C10 C88 C91 C11292
  have C11674 := proofC11674 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C16 C17 C24 C28 C29 C32 C33 C34 C49 C63 C80 C84 C93 C141 C147 C157 C2850 C5906 C11426 C11651 C11655 C11660 C11667 C11670 C11671 C11672
  have C11675 := proofC11675 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C10 C12 C21 C28 C29 C40 C60 C61 C62 C64 C65 C71 C80 C90 C93 C103 C106 C109 C111 C267 C307 C1003 C1969 C2389 C2808 C2829 C2850 C11132 C11651 C11653 C11655 C11660 C11666 C11667 C11670 C11671 C11674
  have C11676 := proofC11676 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C86 C150 C11466 C11665
  have C11677 := proofC11677 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C11675 C11676
  have C11678 := proofC11678 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C29 C11660 C11667 C11670 C11671 C11676
  have C11682 := proofC11682 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C69 C11677
  have C11683 := proofC11683 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C201 C11677
  have C11684 := proofC11684 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C202 C11677
  have C11688 := proofC11688 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C71 C11678
  have C11689 := proofC11689 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C228 C11678
  have C11690 := proofC11690 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C229 C11678
  have C11694 := proofC11694 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C11673 C11682
  have C11698 := proofC11698 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C11653 C11688
  have C11699 := proofC11699 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C9608 C11684 C11689
  have C11700 := proofC11700 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C10531 C11683 C11690
  have C11706 := proofC11706 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C93 C11694
  have C11714 := proofC11714 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C103 C11698
  have C11715 := proofC11715 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C215 C11699 C11700
  have C11734 := proofC11734 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C2388 C11706 C11714
  have C11735 := proofC11735 d01 d02 d03 d04 d05 d06 d07 d12 d13 d14 d15 d16 d17 d23 d24 d25 d26 d27 d34 d35 d36 d37 d45 d46 d47 d56 d57 d67 C79 C11715 C11734
  exact C11735
#print axioms noOctagonOrders
end OSP.Octagon
