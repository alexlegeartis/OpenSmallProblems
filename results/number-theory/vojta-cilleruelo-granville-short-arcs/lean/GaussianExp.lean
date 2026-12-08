import GaussianUniform
import Mathlib.Analysis.Complex.Exponential
namespace OSP.GaussianArc

theorem exp_I_sub_one_exact (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  have hun (r : ℝ) : ‖Complex.exp (Complex.I*(r:ℂ))‖ = 1 := by simp [Complex.norm_exp]
  have hsum (r : ℝ) (k : ℕ) :
      ‖Complex.exp (Complex.I *((k*r:ℝ):ℂ))-1‖ ≤ (k:ℝ)*‖Complex.exp (Complex.I*(r:ℂ))-1‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : Complex.exp (Complex.I *((((k+1:ℕ):ℝ)*r:ℝ):ℂ))-1 =
          Complex.exp (Complex.I *((k*r:ℝ):ℂ))*(Complex.exp (Complex.I*(r:ℂ))-1) +
            (Complex.exp (Complex.I *((k*r:ℝ):ℂ))-1) := by
        rw [show Complex.I *((((k+1:ℕ):ℝ)*r:ℝ):ℂ) =
          Complex.I *((k*r:ℝ):ℂ) + Complex.I*(r:ℂ) by push_cast; ring, Complex.exp_add]
        ring
      rw [heq]
      calc
        _ ≤ ‖Complex.exp (Complex.I *((k*r:ℝ):ℂ))*(Complex.exp (Complex.I*(r:ℂ))-1)‖ +
            ‖Complex.exp (Complex.I *((k*r:ℝ):ℂ))-1‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_mul,hun,one_mul,Nat.cast_succ]; linarith only [ih]
  by_contra! hh
  let e := ‖Complex.exp (Complex.I * (x:ℂ)) - 1‖ - |x|
  have he : 0 < e := by dsimp [e]; linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 (max |x| (|x|^2/e)))
  have hn₀ : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hn.le)
  let r := x/(n:ℝ)
  have hr : |r| ≤ 1 := by
    dsimp [r]
    rw [abs_div,abs_of_pos hn₀,div_le_iff₀ hn₀,one_mul]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hn.le
  have hnrm : ‖Complex.I*(r:ℂ)‖ = |r| := by simp [Complex.norm_real,Real.norm_eq_abs]
  have hs := Complex.norm_exp_sub_one_sub_id_le (show ‖Complex.I*(r:ℂ)‖ ≤ 1 from hnrm.symm ▸ hr)
  have hstep : ‖Complex.exp (Complex.I*(r:ℂ))-1‖ ≤ |r| + |r|^2 := by
    calc
      _ = ‖(Complex.I*(r:ℂ)) + (Complex.exp (Complex.I*(r:ℂ))-1-Complex.I*(r:ℂ))‖ := by congr 1; ring
      _ ≤ ‖Complex.I*(r:ℂ)‖ + ‖Complex.exp (Complex.I*(r:ℂ))-1-Complex.I*(r:ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hnrm]; rw [hnrm] at hs; linarith
  have hnr : (n:ℝ)*r=x := by dsimp [r]; field_simp
  have hb := (hsum r n).trans (mul_le_mul_of_nonneg_left hstep hn₀.le)
  rw [hnr] at hb
  have he' : |x|^2 / (n:ℝ) < e :=
    (div_lt_iff₀ hn₀).mpr (by
      have hh' := (div_lt_iff₀ he).mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn)
      rwa [mul_comm] at hh')
  have hc : (n:ℝ)*(|r|+|r|^2) = |x|+|x|^2/(n:ℝ) := by
    dsimp [r]
    rw [abs_div,abs_of_pos hn₀]
    field_simp
  rw [hc] at hb
  dsimp [e] at he'
  linarith

#print axioms exp_I_sub_one_exact
end OSP.GaussianArc
