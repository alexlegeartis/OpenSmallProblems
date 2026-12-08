import ChaosContent
namespace OSP.Chaos

theorem bad_content_modulus {c a : ℕ} (hc : 0<c) (hcop : c.Coprime a)
    (hbad : c ≤ content c a) : c ∣ a^2+1 := by
  obtain ⟨k,hk⟩ := content_dvd_two_c hcop
  have hkg : k≤2 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right 3 hbad]
  have hkpos : 0<k := by
    by_contra! h
    have : k=0 := by omega
    simp [this] at hk
    omega
  have hd : c ∣ content c a := by
    have h : k=1 ∨ k=2 := by omega
    rcases h with h | h
    · refine ⟨2,?_⟩
      simp [h] at hk
      omega
    · refine ⟨1,?_⟩
      rw [h] at hk
      omega
  have h₁ : (c:ℤ) ∣ pc c a := (Int.natCast_dvd_natCast.mpr hd).trans (content_dvd_pc c a)
  have h₂ : (c:ℤ) ∣ 2*(a:ℤ)*c := dvd_mul_left _ _
  have he : (a:ℤ)^2+1 = pc c a + 2*(a:ℤ)*c := by unfold pc; ring
  have : (c:ℤ) ∣ (a:ℤ)^2+1 := he ▸ dvd_add h₁ h₂
  exact_mod_cast this

#print axioms bad_content_modulus
end OSP.Chaos
