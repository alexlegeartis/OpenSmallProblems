import BorsukJungPlace
import BorsukSixTheorem
import BorsukRows

open Set Metric
namespace OSP.Borsuk

theorem lassakInput_verified : LassakInput := by
  classical
  intro m A hA
  let R := jungRadius m
  let E := EuclideanSpace ℝ (Fin (m+1))
  have hr : 0≤R := Real.sqrt_nonneg _
  by_cases hne : A.Nonempty
  · let D : Set E := (fun x : Fin (m+1) → ℝ => WithLp.toLp 2 x) '' A
    let K := closure D
    have conv (x y : EuclideanSpace ℝ (Fin (m+1))) : sqDistance x.ofLp y.ofLp=‖x-y‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      rfl
    have hD : ∀ x∈D,∀ y∈D, ‖x-y‖^2≤1 := by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      rw [←conv]
      exact hA a ha b hb
    obtain ⟨b,hb⟩ := hne
    let b' : E := WithLp.toLp 2 b
    have hb' : b'∈D := ⟨b,hb,rfl⟩
    have hDB : D⊆closedBall b' 1 := by
      intro x hx
      rw [mem_closedBall,dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [one_pow]; exact hD x hx b' hb')
    have hK : IsCompact K := (isBounded_closedBall.subset hDB).isCompact_closure
    have hKD : ∀ x∈K, ∀ y∈K, ‖x-y‖^2≤1 := by
      intro x hx y hy
      have h_y (z : E) (hz : z∈D) : ‖z-y‖^2≤1 :=
        closure_minimal (hD z hz) (isClosed_le (show Continuous (fun t : E => ‖z-t‖^2) by fun_prop) continuous_const) hy
      exact closure_minimal h_y (isClosed_le (show Continuous (fun t : E => ‖t-y‖^2) by fun_prop) continuous_const) hx
    obtain ⟨c,r,hr0,hr2,hball,q,hq,hf⟩ := euclidean_jung_compact hK ⟨b',subset_closure hb'⟩ hKD
    have hR2 : R^2=((m:ℝ)+1)/(2*((m:ℝ)+2)) := by dsimp [R,jungRadius]; exact Real.sq_sqrt (by positivity)
    have hrR : r≤R := (sq_le_sq₀ hr0 hr).mp <| by
      rw [hR2]
      simpa only [Nat.cast_add,Nat.cast_one,show (m:ℝ)+1+1=(m:ℝ)+2 by ring] using hr2
    apply lassak_place_from_farthest (c := c.ofLp) (p := q.ofLp) hr0 hrR
    · intro x hx
      rw [show x=(WithLp.toLp 2 x : E).ofLp from rfl,conv]
      apply (sq_le_sq₀ (norm_nonneg _) hr0).2
      exact hball _ (subset_closure ⟨x,hx,rfl⟩)
    · rw [conv,hf]
    · intro x hx
      rw [show x=(WithLp.toLp 2 x : E).ofLp from rfl,conv]
      exact hKD _ (subset_closure ⟨x,hx,rfl⟩) _ hq
  · let f : A → {z : (Fin m → ℝ)×ℝ // InLens R z} := fun x => (hne ⟨x.1,x.2⟩).elim
    exact ⟨f,fun x _ => (hne ⟨x.1,x.2⟩).elim⟩

#print axioms lassakInput_verified
end OSP.Borsuk
