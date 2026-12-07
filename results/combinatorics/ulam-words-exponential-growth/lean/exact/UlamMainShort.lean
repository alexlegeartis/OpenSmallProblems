import UlamCertSeed
import UlamCertReturnShort
import UlamCertEarly
import UlamCertLate

namespace OSP.UlamExact
theorem shortReturn_certificate (i : Fin 6) : SameState (rep i ++ qshort i) S := by
  fin_cases i
  · exact Certified.same cert_ret0 cert_seed (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_ret1 cert_seed (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_ret2 cert_seed (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_ret3 cert_seed (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_ret4 cert_seed (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_ret5 cert_seed (by decide) (by decide) (by decide) (by decide +kernel)

theorem return_certificate (i : Fin 6) : SameState (rep i ++ ret i) S := by
  rw [ret_split, ← List.append_assoc]
  exact seed_loops_apply (shortReturn_certificate i)
    (Certified.same cert_loopA cert_seed (by decide) (by decide) (by decide) (by decide +kernel))
    (Certified.same cert_loopB cert_seed (by decide) (by decide) (by decide) (by decide +kernel)) i

theorem branch_certificate (i : Fin 6) (b : Bool) : SameState (rep i ++ branch i b) (rep (next i b)) := by
  fin_cases i <;> cases b
  · exact Certified.same cert_e00 cert_r3 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e01 cert_r0 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e10 cert_r4 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e11 cert_r0 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e20 cert_r4 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e21 cert_r0 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e30 cert_r1 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e31 cert_r5 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e40 cert_r1 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e41 cert_r5 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e50 cert_r2 (by decide) (by decide) (by decide) (by decide +kernel)
  · exact Certified.same cert_e51 cert_r5 (by decide) (by decide) (by decide) (by decide +kernel)

theorem terminal_certificate (k : ℕ) (hk : slots k) :
    Safe (S ++ term k) ∧ ulam (S ++ term k) = true := by
  rcases hk with hk|hk|hk|hk <;> subst k
  · exact ⟨cert_seed.safe, cert_seed.ulam_true (by decide +kernel)⟩
  · exact ⟨cert_term1.safe, cert_term1.ulam_true (by decide +kernel)⟩
  · exact ⟨cert_term14.safe, cert_term14.ulam_true (by decide +kernel)⟩
  · exact ⟨cert_term11.safe, cert_term11.ulam_true (by decide +kernel)⟩

theorem rep0_same : SameState (rep 0) (rep 0) :=
  Certified.same cert_r0 cert_r0 (by decide) (by decide) rfl rfl


theorem erdosBinaryUlamGrowth (n : ℕ) (hn : 95 ≤ n) {ρ : ℝ} (hρ : 1 < ρ)
    (hroot : (ρ⁻¹)^4 + (ρ⁻¹)^12 = 1) :
    ρ^((n:ℤ)-103) ≤ (u n : ℝ) :=
  binary_ulam_growth return_certificate branch_certificate terminal_certificate rep0_same n hn hρ hroot

theorem erdosBinaryUlamExponential :
    ∃ ρ : ℝ, 1 < ρ ∧ (ρ⁻¹)^4 + (ρ⁻¹)^12 = 1 ∧
      ∀ n : ℕ, 95 ≤ n → ρ^((n:ℤ)-103) ≤ (u n : ℝ) := by
  obtain ⟨ρ,hρ,hr⟩ := definingRoot_exists
  exact ⟨ρ,hρ,hr,fun n hn => erdosBinaryUlamGrowth n hn hρ hr⟩

#print axioms erdosBinaryUlamGrowth
#print axioms erdosBinaryUlamExponential
end OSP.UlamExact
