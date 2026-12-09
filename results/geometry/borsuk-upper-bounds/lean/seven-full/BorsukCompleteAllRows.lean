import BorsukLassakVerified
import BorsukSevenThinRoot
import BorsukStrict

namespace OSP.Borsuk

@[simp] theorem borsuk_six_thirty_verified : BorsukUpper 6 30 :=
  borsuk_six_thirty lassakInput_verified

theorem borsuk_rows_eight_to_twenty_verified :
    ∀ row ∈ rowsEightToTwenty, BorsukUpper row.1 row.2 :=
  borsuk_rows_eight_to_twenty lassakInput_verified

theorem borsuk_strict_against_old_verified (ds : List ℕ) (hds : OSP.BorsukAcuteBlocks.oldDims ds)
    (hsize : 7 ≤ ds.sum) :
    ∃ k, k < OSP.BorsukAcuteBlocks.oldProduct ds+1 ∧ BorsukUpper (ds.sum+1) k :=
  strict_against_old lassakInput_verified ds hds hsize

theorem borsuk_seven_forty_four_verified : BorsukUpper 7 44 := by
  intro A hA
  let B : Set E7 := (fun x : Fin 7 → ℝ => WithLp.toLp 2 x) '' A
  have hD (x y : E7) : sqDistance x.ofLp y.ofLp=‖x-y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hn : ∀ x∈B,∀ y∈B, ‖x-y‖^2≤1 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [←hD]
    exact hA x hx y hy
  obtain ⟨j,hj,tag,q,hq,hh⟩ := ThinCertificate.borsuk_seven_upper_forty_four hn
  let f (x : A) : B := ⟨WithLp.toLp 2 x.1,⟨x.1,x.2,rfl⟩⟩
  refine ⟨j,hj,tag ∘ f,q,hq,?_⟩
  intro x y he
  simpa only [←hD,f] using hh (f x) (f y) he

#print axioms borsuk_six_thirty_verified
#print axioms borsuk_seven_forty_four_verified
#print axioms borsuk_rows_eight_to_twenty_verified
#print axioms borsuk_strict_against_old_verified
end OSP.Borsuk
