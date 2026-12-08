import CSSIntegerRays
namespace OSP.CSS
open scoped BigOperators Matrix

theorem tail_det_ne_zero_from_span {n : ℕ} (p : Fin (n+1)→Fin n→ℤ)
    (hspan : Submodule.span ℝ (Set.range (rayReal p))=⊤)
    (u : Fin (n+1)→ℝ) (hu : 0<u 0) (h : ∑ i,u i • rayReal p i=0) :
    (tailMatrix p).det≠0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := tailMatrix p
  let N : Matrix (Fin n) (Fin n) ℝ := M.map (Int.castRingHom ℝ)
  have hsurj : Function.Surjective N.mulVec := by
    intro x
    have hx : x∈Submodule.span ℝ (Set.range (rayReal p)) := by rw [hspan]; exact Submodule.mem_top
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R:=ℝ) (v:=rayReal p)).mp hx
    refine ⟨fun i=>a i.succ-(a 0/u 0)*u i.succ,?_⟩
    funext j
    have hj := congrFun h j
    have ha' := congrFun ha j
    rw [Fin.sum_univ_succ] at hj ha'
    simp only [Pi.add_apply,Pi.zero_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,rayReal] at hj ha'
    change (∑ i : Fin n,(p i.succ j:ℝ)*(a i.succ-(a 0/u 0)*u i.succ))=x j
    have S : (∑ i : Fin n,(p i.succ j:ℝ)*(a i.succ-(a 0/u 0)*u i.succ)) =
        (∑ i : Fin n,a i.succ*(p i.succ j:ℝ)) -
          (a 0/u 0)*(∑ i : Fin n,u i.succ*(p i.succ j:ℝ)) := by
      rw [Finset.mul_sum,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have U : (∑ i : Fin n,u i.succ*(p i.succ j:ℝ)) = -u 0*(p 0 j:ℝ) := by linarith
    rw [S,U]
    have T : (a 0/u 0)*(-u 0*(p 0 j:ℝ)) = -a 0*(p 0 j:ℝ) := by
      field_simp [hu.ne']
    rw [T]
    linarith
  have hN : N.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det N).mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)).ne_zero
  intro hd
  apply hN
  have e : N.det=(M.det:ℝ) := (Int.castRingHom ℝ |>.map_det M).symm
  rw [e,show M.det=0 from hd,Int.cast_zero]

theorem positive_integer_relation_of_span {n : ℕ} (p : Fin (n+1)→Fin n→ℤ)
    (hspan : Submodule.span ℝ (Set.range (rayReal p))=⊤)
    (u : Fin (n+1)→ℝ) (hu : ∀ i,0<u i) (h : ∑ i,u i • rayReal p i=0) :
    ∃ A : Fin (n+1)→ℕ, (∀ i,0<A i) ∧ ∑ i,(A i:ℝ) • rayReal p i=0 :=
  positive_integer_relation_of_det p (tail_det_ne_zero_from_span p hspan u (hu 0) h) u hu h

#print axioms positive_integer_relation_of_span
end OSP.CSS
