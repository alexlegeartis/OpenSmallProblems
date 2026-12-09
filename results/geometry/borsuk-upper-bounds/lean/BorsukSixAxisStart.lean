import BorsukRows
open scoped BigOperators
namespace OSP.Borsuk

/-- A signed axis normal cell of the five-dimensional generating polytope. -/
def AxisFiveNormal (q : ℝ) (j : Fin 5) (s : ℝ) (x : Fin 5 → ℝ) : Prop :=
  0 ≤ s*x j ∧ (∀ i, |x i| ≤ s*x j) ∧
    ∀ e : Fin 5 → ℝ, (∀ i, (e i)^2=1) → (∏ i,e i)=1 →
      (∑ i,e i*x i) ≤ (1+q)*(s*x j)

/-- The convex quadratic vertex enumeration can be replaced by the tail inequality. -/
theorem five_axis_tail_norm {q s : ℝ} {j : Fin 5} {x : Fin 5 → ℝ}
    (h : AxisFiveNormal q j s x) (hs : s^2=1) :
    (∑ i ∈ Finset.univ.erase j, (x i)^2) ≤ (q*(s*x j))^2 := by
  classical
  let T := (Finset.univ : Finset (Fin 5)).erase j
  have hTc : T.card=4 := by simp [T,Finset.card_erase_of_mem]
  have hsum := Finset.sum_erase_add Finset.univ (fun i => |x i|) (Finset.mem_univ j)
  have hax : |x j|=s*x j := by
    have hn := h.1
    rcases sq_eq_one_iff.mp hs with hs|hs
    · rw [hs,one_mul] at hn ⊢
      exact abs_of_nonneg hn
    · rw [hs,neg_one_mul] at hn ⊢
      exact abs_of_nonpos (by linarith)
  rcases coordSign_cases x with hp|hn
  · have hw : (∑ i, |x i|) ≤ (1+q)*(s*x j) := by
      simpa only [coordSign_abs] using h.2.2 (coordSign x) (coordSign_sq x) hp
    have hsq := tail_norm_from_l1_sub_twice T (f:=fun i => |x i|) (c:=0) (A:=q*(s*x j))
      (by norm_num) (by omega) (fun i _ => abs_nonneg _) (by dsimp [T]; linarith only [hsum,hw,hax])
    simpa only [sq_abs] using hsq
  · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t,_,ht⟩ := Finset.exists_min_image T (fun i => |x i|) hne
    have he : (∏ i,flipAt (coordSign x) t i)=1 := by rw [prod_flip,hn,neg_neg]
    have he₂ (i : Fin 5) : (flipAt (coordSign x) t i)^2=1 := by
      by_cases hh:i=t <;> simp [flipAt,hh,coordSign_sq]
    have hw := h.2.2 _ he₂ he
    rw [score_flip_min] at hw
    have hsq := tail_norm_from_l1_sub_twice T (f:=fun i => |x i|) (c:=|x t|) (A:=q*(s*x j))
      (abs_nonneg _) (by omega) ht (by dsimp [T]; linarith only [hsum,hw,hax])
    simpa only [sq_abs] using hsq

theorem five_normal_axes_inner_bound {q s : ℝ} {j : Fin 5} {x y : Fin 5 → ℝ}
    (hq : 0 ≤ q) (hs : s^2=1) (hx : AxisFiveNormal q j s x) (hy : AxisFiveNormal q j s y)
    (ex : energy x=1) (ey : energy y=1) :
    (1-q^2)/(1+q^2) ≤ coordinatesDot x y := by
  let T := (Finset.univ : Finset (Fin 5)).erase j
  let d := 1+q^2
  have hd : 0 < d := by dsimp [d]; positivity
  let A := s*x j
  let B := s*y j
  have hA : A^2=(x j)^2 := by dsimp [A]; rw [mul_pow,hs,one_mul]
  have hB : B^2=(y j)^2 := by dsimp [B]; rw [mul_pow,hs,one_mul]
  have hAx : 0 ≤ A := hx.1
  have hBy : 0 ≤ B := hy.1
  have sx : (∑ i ∈ T,(x i)^2)+A^2=1 := by
    rw [hA]
    exact (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)).trans ex
  have sy : (∑ i ∈ T,(y i)^2)+B^2=1 := by
    rw [hB]
    exact (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)).trans ey
  have tx := five_axis_tail_norm hx hs
  have ty := five_axis_tail_norm hy hs
  have lx : 1/d ≤ A^2 := (div_le_iff₀ hd).mpr (by
    change (∑ i ∈ T,(x i)^2) ≤ (q*A)^2 at tx
    dsimp [d]; nlinarith only [tx,sx])
  have ly : 1/d ≤ B^2 := (div_le_iff₀ hd).mpr (by
    change (∑ i ∈ T,(y i)^2) ≤ (q*B)^2 at ty
    dsimp [d]; nlinarith only [ty,sy])
  have ht : (1/d)^2 ≤ (A*B)^2 := by
    rw [mul_pow,pow_two]
    exact mul_le_mul lx ly (by positivity) (sq_nonneg A)
  have AB : 1/d ≤ A*B := by
    have h := mul_nonneg hAx hBy
    nlinarith only [ht,h,show 0 ≤ 1/d by positivity]
  have hr : 1-1/d=q^2/d := by dsimp [d]; field_simp; ring
  have ux : (∑ i ∈ T,(x i)^2) ≤ q^2/d := by rw [← hr]; linarith only [sx,lx]
  have uy : (∑ i ∈ T,(y i)^2) ≤ q^2/d := by rw [← hr]; linarith only [sy,ly]
  have hh := Finset.sum_mul_sq_le_sq_mul_sq T x y
  have hh' := mul_le_mul ux uy
    (show 0 ≤ ∑ i ∈ T,(y i)^2 by positivity) (show 0 ≤ q^2/d by positivity)
  have htail : -(q^2/d) ≤ ∑ i ∈ T,x i*y i := by
    nlinarith only [hh,hh',show 0 ≤ q^2/d by positivity]
  have hsum := Finset.sum_erase_add Finset.univ (fun i => x i*y i) (Finset.mem_univ j)
  change (∑ i ∈ T,x i*y i)+x j*y j=coordinatesDot x y at hsum
  have hp : x j*y j=A*B := by
    dsimp [A,B]
    calc
      _ = s^2*(x j*y j) := by rw [hs,one_mul]
      _ = _ := by ring
  rw [hp] at hsum
  change (1-q^2)/d ≤ coordinatesDot x y
  rw [sub_div]
  linarith only [AB,htail,hsum]

#print axioms five_axis_tail_norm
#print axioms five_normal_axes_inner_bound
end OSP.Borsuk
