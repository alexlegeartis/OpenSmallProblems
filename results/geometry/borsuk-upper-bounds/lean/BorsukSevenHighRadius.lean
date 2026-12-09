import BorsukSevenCircumcenterContacts

open Set Metric
namespace OSP.Borsuk

/-- The high-radius branch holds on every nonempty diameter-at-most-one subset of
Euclidean seven-space whose least enclosing radius is at least 0.6576. -/
theorem borsuk_seven_high_minimum_enclosing_radius {A : Set E7}
    (hs : A.Nonempty) (hA : ∀ x∈A, ∀ y∈A, ‖x-y‖^2≤1)
    (hlarge : ∀ (c : E7) (R : ℝ), (∀ x∈A, dist x c ≤ R) → 6576/10000 ≤ R) :
    StrictCover (fun x y : A => ‖x.1-y.1‖^2) 44 := by
  obtain ⟨a,ha⟩ := hs
  have ha' : A ⊆ closedBall a 1 := by
    intro x hx
    rw [mem_closedBall,dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hA x hx a ha)
  let K := closure A
  have hK : IsCompact K := (isBounded_closedBall.subset ha').isCompact_closure
  obtain ⟨c,r,hr,hb,_,hmin⟩ := exists_minimum_enclosing_ball_seven hK ⟨a,subset_closure ha⟩
  have hr' : 6576/10000 ≤ r := hlarge c r fun x hx => hb x (subset_closure hx)
  have hxK : ∀ x∈K, ∀ y∈K, ‖x-y‖^2 ≤ 1 := by
    intro x hx y hy
    have h₂ (z : E7) (hz : z∈A) : ‖z-y‖^2 ≤ 1 :=
      closure_minimal (hA z hz) (isClosed_le (show Continuous (fun w : E7 => ‖z-w‖^2) by fun_prop) continuous_const) hy
    exact closure_minimal h₂ (isClosed_le (show Continuous (fun w : E7 => ‖w-y‖^2) by fun_prop) continuous_const) hx
  let B := (fun x : E7 => x-c) '' K
  have hB : IsCompact B := hK.image (continuous_id.sub continuous_const)
  have hBball : ∀ x∈B, ‖x‖ ≤ r := by
    rintro _ ⟨y,hy,rfl⟩
    simpa [dist_eq_norm] using hb y hy
  have hBmin : ∀ d : E7, ∃ y∈B, r ≤ ‖y-d‖ := by
    intro d
    obtain ⟨y,hy,h⟩ := hmin (c+d)
    exact ⟨y-c,⟨y,hy,rfl⟩,by simpa [dist_eq_norm,sub_sub] using h⟩
  have hC := centered_enclosing_minimum_contact_hull hB (by linarith) hBball hBmin
  have hD : ∀ x∈B, ∀ y∈B, ‖x-y‖^2≤1 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa [sub_sub_sub_cancel_right] using hxK x hx y hy
  obtain ⟨j,hj,tag,q,hq,h⟩ :=
    borsuk_seven_high_of_centered_contact_hull hD
      (fun x hx => (sq_le_sq₀ (norm_nonneg _) hr).2 (hBball x hx)) hr' hC
  let liftA (x : A) : B := ⟨x.1-c,⟨x.1,subset_closure x.2,rfl⟩⟩
  refine ⟨j,hj,tag ∘ liftA,q,hq,?_⟩
  intro x y he
  simpa [liftA,sub_sub_sub_cancel_right] using h (liftA x) (liftA y) he

#print axioms borsuk_seven_high_minimum_enclosing_radius
end OSP.Borsuk
