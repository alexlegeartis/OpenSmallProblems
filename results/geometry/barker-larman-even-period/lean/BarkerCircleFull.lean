import BarkerCircle

open Set Function Filter
namespace OSP.Barker
namespace LiftPair
variable (P : LiftPair)

theorem proj_surj : Surjective P.proj := Quotient.exists_rep

theorem Fsymm_respects {x y : ℝ} (h : P.proj x = P.proj y) :
    P.proj (P.F.symm x) = P.proj (P.F.symm y) := by
  obtain ⟨k,rfl⟩ := (P.proj_eq_iff x y).mp h
  refine (P.proj_eq_iff _ _).mpr ⟨k,P.F.injective ?_⟩
  rw [P.F.apply_symm_apply,P.translate_F,P.F.apply_symm_apply]

def Finv : P.Circle → P.Circle :=
  Quotient.lift (fun x => P.proj (P.F.symm x)) (fun _x _y h => P.Fsymm_respects (Quotient.sound h))

theorem Fcirc_cont : Continuous P.Fcirc :=
  continuous_coinduced_dom.mpr ((AddCircle.continuous_mk' P.T).comp P.F.continuous)

theorem Finv_cont : Continuous P.Finv :=
  continuous_coinduced_dom.mpr ((AddCircle.continuous_mk' P.T).comp P.F.symm.continuous)

def Fhome : P.Circle ≃ₜ P.Circle where
  toFun := P.Fcirc
  invFun := P.Finv
  left_inv y := by
    obtain ⟨x,rfl⟩ := P.proj_surj y
    change P.proj (P.F.symm (P.F x)) = P.proj x
    rw [P.F.symm_apply_apply]
  right_inv y := by
    obtain ⟨x,rfl⟩ := P.proj_surj y
    change P.proj (P.F (P.F.symm x)) = P.proj x
    rw [P.F.apply_symm_apply]
  continuous_toFun := P.Fcirc_cont
  continuous_invFun := P.Finv_cont

theorem circle_coincidence_invariant (x : P.Circle) (h : P.Fcirc x = P.Gcirc x) :
    P.Fcirc (P.Fcirc x) = P.Gcirc (P.Fcirc x) ∧
    P.Fcirc (P.Finv x) = P.Gcirc (P.Finv x) := by
  obtain ⟨z,rfl⟩ := P.proj_surj x
  have h' := (P.circ_agree_iff z).mp h
  exact ⟨(P.circ_agree_iff (P.F z)).mpr (P.eq_at_F h'),
    (P.circ_agree_iff (P.F.symm z)).mpr (P.inv_invariant h')⟩

theorem circle_transport_actual (y : P.Circle) (hy : y ∈ P.mismatch) :
    P.Fcirc '' connectedComponentIn P.mismatch y =
      connectedComponentIn P.mismatch (P.Fcirc y) := by
  obtain ⟨z,rfl⟩ := P.proj_surj y
  have hne : P.F z ≠ P.G z := fun he => hy ((P.circ_agree_iff z).mpr he)
  obtain ⟨a,b,hab,hz⟩ := P.gap_at hne
  rw [P.gap_image_component hab hz,P.Fcirc_gap_image hab]
  exact (P.gap_image_component (P.gap_transport hab) ⟨P.F.strictMono hz.1,P.F.strictMono hz.2⟩).symm

theorem circle_return_actual (y : P.Circle) (hy : y ∈ P.mismatch) {a b : ℝ}
    (hab : P.IsGap a b) {z : ℝ} (hyz : P.proj z=y) (hz : z ∈ Ioo a b)
    (n : ℕ) :
    (P.Fcirc^[n]) '' connectedComponentIn P.mismatch y =
      connectedComponentIn P.mismatch y ↔ P.Returns a n := by
  rw [← hyz,P.gap_image_component hab hz,P.component_returns_iff hab]

end LiftPair

theorem tangent_equation_circle_period {r : ℝ} {F G : ℝ ≃o ℝ}
    (H : TangentEquation r F G) (hn : F≠G) :
    let P := H.liftPair
    let Q := H.swap.liftPair
    (∃ x : P.Circle, P.Fcirc x = P.Gcirc x) ∧
    (∀ x : P.Circle, P.Fcirc x = P.Gcirc x →
        P.Fcirc (P.Fcirc x) = P.Gcirc (P.Fcirc x) ∧
        P.Fcirc (P.Finv x) = P.Gcirc (P.Finv x)) ∧
    ∃ p q : ℕ, 0<p ∧ 4≤q ∧ Even q ∧ p.Coprime q ∧
      RotationIs F (2*Real.pi) (p/q) ∧ RotationIs G (2*Real.pi) (p/q) ∧
      ∀ y : P.Circle, y ∈ P.mismatch →
        let Z := connectedComponentIn P.mismatch y
        (P.Fcirc^[q]) '' Z = Z ∧ (P.Gcirc^[q]) '' Z = Z ∧
        (∀ n, 0<n → (P.Fcirc^[n]) '' Z = Z → q≤n) ∧
        (∀ n, 0<n → (P.Gcirc^[n]) '' Z = Z → q≤n) := by
  let P := H.liftPair
  let Q := H.swap.liftPair
  obtain ⟨⟨x,hx⟩,_,hcover,p,q,hp,hq,hE,hcop,hFrot,hGrot,hgap⟩ :=
    tangent_equation_even_period H hn
  refine ⟨⟨P.proj x,(P.circ_agree_iff x).mpr hx⟩,P.circle_coincidence_invariant,
    p,q,hp,hq,hE,hcop,hFrot,hGrot,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := P.proj_surj y
  have hne : F z ≠ G z := fun he => hy ((P.circ_agree_iff z).mpr he)
  obtain ⟨a,b,hab,hz⟩ := hcover z hne
  have hab' : Q.IsGap a b := ⟨hab.1,hab.2.1.symm,hab.2.2.1.symm,
    fun x hx hn => hab.2.2.2 x hx hn.symm⟩
  have hP : connectedComponentIn P.mismatch (P.proj z) = P.proj '' Ioo a b :=
    P.gap_image_component hab hz
  obtain ⟨hfa,hfb,hga,hgb,hfmin,hgmin⟩ := hgap a b hab
  let eqF := fun n => P.component_returns_iff hab n
  let eqG := fun n => Q.component_returns_iff hab' n
  change (P.Fcirc^[q]) '' _ = _ ∧ (P.Gcirc^[q]) '' _ = _ ∧ _
  rw [hP]
  refine ⟨(eqF q).mpr ⟨(p:ℤ),?_⟩,(eqG q).mpr ⟨(p:ℤ),?_⟩,?_⟩
  · push_cast
    exact hfa
  · push_cast
    exact hga
  · exact ⟨fun n hn he => hfmin n hn ((eqF n).mp he),
      fun n hn he => hgmin n hn ((eqG n).mp he)⟩

theorem unique_of_no_even_rotation {r : ℝ} {F G : ℝ ≃o ℝ}
    (H : TangentEquation r F G)
    (h : ¬ ∃ p q : ℕ, 0<p ∧ 4≤q ∧ Even q ∧ p.Coprime q ∧
      RotationIs F (2*Real.pi) (p/q)) : F=G := by
  by_contra hn
  obtain ⟨_,_,_,p,q,hp,hq,hE,hC,hF,_⟩ := tangent_equation_even_period H hn
  exact h ⟨p,q,hp,hq,hE,hC,hF⟩

#print axioms LiftPair.Fhome
#print axioms LiftPair.circle_transport_actual
#print axioms tangent_equation_circle_period
#print axioms unique_of_no_even_rotation
end OSP.Barker
