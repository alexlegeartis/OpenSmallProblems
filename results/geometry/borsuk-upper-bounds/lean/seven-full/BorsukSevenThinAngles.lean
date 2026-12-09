import BorsukSevenThinActualPoint
import BorsukSevenMiddlePairs
open scoped BigOperators RealInnerProductSpace
open OSP.Borsuk.ThickCertificate (rowRHi rowT rowU)
namespace OSP.Borsuk.ThinCertificate

private def aft (x : Fin 6 → ℝ) (i : Fin 5) : ℝ := x i.succ
private theorem tail_energy (x : Fin 6 → ℝ) : energy (aft x)+(x 0)^2=energy x := by
  unfold energy aft
  rw [add_comm]
  exact (Fin.sum_univ_succ (fun i : Fin 6 => (x i)^2)).symm
private theorem tail_dot (x y : Fin 6 → ℝ) :
    coordinatesDot x y=x 0*y 0+coordinatesDot (aft x) (aft y) := by
  unfold coordinatesDot aft
  rw [Fin.sum_univ_succ]

theorem thin_negative_axis_join {x y : Fin 6 → ℝ} {J D G : ℝ}
    (ex : energy x=1) (ey : energy y=1)
    (hJ : 0≤J) (hx : x 0≤-J) (hy : SevenAxisCell 0 true y)
    (hd0 : 0≤D) (hd : 1-J^2≤D^2) (hg : (111804/100000:ℝ)*D-J≤(3/2)*G) :
    -G≤coordinatesDot x y := by
  obtain ⟨hy0,hys⟩ := seven_retained_minus_axis_sq hy
  have hE : energy (aft y) = ∑ k ∈ tails 0,(y k)^2 := by
    have h := Finset.sum_erase_add Finset.univ (fun k : Fin 6 => (y k)^2) (Finset.mem_univ 0)
    change (∑ k ∈ tails 0,(y k)^2)+(y 0)^2=energy y at h
    linarith only [h,tail_energy y]
  have hy2 : (2/3:ℝ)^2≤(y 0)^2 := by rw [←hE] at hys; linarith only [tail_energy y,ey,hys]
  have hymin : (2/3:ℝ)≤ -y 0 := (sq_le_sq₀ (by norm_num) hy0).mp (by rwa [neg_sq])
  have HEs : energy (aft y)≤((2/3)*(111804/100000):ℝ)^2 := by
    linarith only [tail_energy y,ey,hy2]
  have hxJ : J≤ -x 0 := by linarith only [hx]
  have hx2 := (sq_le_sq₀ hJ (hJ.trans hxJ)).2 hxJ
  rw [neg_sq] at hx2
  have HEx : energy (aft x)≤D^2 := by linarith only [tail_energy x,ex,hd,hx2]
  have hxs : Real.sqrt (energy (aft x))≤D := (Real.sqrt_le_left hd0).2 HEx
  have hys : Real.sqrt (energy (aft y))≤(2/3)*(111804/100000) :=
    (Real.sqrt_le_left (by norm_num)).2 HEs
  have hxy := mul_le_mul hxJ hymin (by norm_num : (0:ℝ)≤2/3) (hJ.trans hxJ)
  rw [neg_mul_neg] at hxy
  let v : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (aft x)
  let w : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (aft y)
  have hv : ‖v‖=Real.sqrt (energy (aft x)) := by
    have H : ‖v‖^2=energy (aft x) := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [←H,Real.sqrt_sq (norm_nonneg _)]
  have hw : ‖w‖=Real.sqrt (energy (aft y)) := by
    have H : ‖w‖^2=energy (aft y) := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
    rw [←H,Real.sqrt_sq (norm_nonneg _)]
  have hi : ⟪v,w⟫=coordinatesDot (aft x) (aft y) := by
    simp [v,w,PiLp.inner_apply,coordinatesDot,RCLike.inner_apply,conj_trivial,mul_comm]
  have htail := abs_real_inner_le_norm v w
  rw [hv,hw,hi] at htail
  have hpr := mul_le_mul hxs hys (Real.sqrt_nonneg _) hd0
  rw [tail_dot]
  nlinarith only [(abs_le.mp htail).1,hpr,hxy,hg]

#print axioms thin_negative_axis_join
end OSP.Borsuk.ThinCertificate
