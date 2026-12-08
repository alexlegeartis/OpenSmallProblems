import ChaosMatrix
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Squarefree.Basic
namespace OSP.Chaos
noncomputable section

theorem sqrt_irrational {D : ℕ} (hd : 1<D) (hs : Squarefree D) : Irrational (Real.sqrt D) := by
  rw [irrational_sqrt_natCast_iff]
  rintro ⟨l, hl⟩
  have hu : IsUnit l := hs l ⟨1,by simpa using hl⟩
  have hl1 : l=1 := Nat.isUnit_iff.mp hu
  rw [hl1] at hl
  omega

theorem rootVal_irrational {D c b a : ℕ} (hD : 1<D) (hs : Squarefree D) (hc : 0<c) (hb : 0<b) :
    Irrational (rootVal D c b a) := by
  unfold rootVal
  apply irrational_div_natCast_iff.mpr
  refine ⟨Nat.ne_of_gt hc,?_⟩
  have he : (c:ℝ)-a = (((c:ℤ)-a : ℤ):ℝ) := by push_cast; rfl
  rw [he,irrational_intCast_add_iff,irrational_natCast_mul_iff]
  exact ⟨Nat.ne_of_gt hb,sqrt_irrational hD hs⟩

/-- Integral affine relation cannot vanish on an irrational point unless both coefficients vanish. -/
theorem irrational_linear {x : ℝ} (hx : Irrational x) (u v : ℤ)
    (h : (u:ℝ)*x+v=0) : u=0 ∧ v=0 := by
  by_contra! hh
  have hnu : u≠0 := by
    intro hu
    have hv : (v:ℝ)=0 := by simpa [hu] using h
    exact hh hu (by exact_mod_cast hv)
  apply (irrational_iff_ne_rational x).mp hx (-v) u hnu
  have hz : (u:ℝ) ≠ 0 := by exact_mod_cast hnu
  apply (eq_div_iff hz).2
  push_cast
  linarith

/-- Elementary Gauss-lemma argument by cross multiplication and a three-coefficient Bézout identity. -/
theorem content_scales_fixing {D c b a : ℕ} (hD : 1<D) (hs : Squarefree D)
    (h : Pell D c b) (hc : 0<c) (hb : 0<b) (V : IM) (lam : ℝ)
    (he : eigenAt (castMat V) (rootVal D c b a) lam) :
    ∃ m : ℤ, (content c a:ℤ)*V 1 0 = m*pa c ∧
      (content c a:ℤ)*(V 1 1-V 0 0) = m*pb c a ∧
      (content c a:ℤ)*(-V 0 1) = m*pc c a := by
  let x := rootVal D c b a
  let A := V 1 0
  let B := V 1 1 - V 0 0
  let C := -V 0 1
  have hfix : (A:ℝ)*x^2+(B:ℝ)*x+(C:ℝ)=0 := eigen_poly V _ _ he
  have hpoly := fixed_poly D c b a h hc
  change (pa c:ℝ)*x^2 + (pb c a:ℝ)*x + (pc c a:ℝ) = 0 at hpoly
  have cross : ((pa c*B - A*pb c a : ℤ):ℝ)*x+
      ((pa c*C-A*pc c a : ℤ):ℝ)=0 := by
    push_cast
    linear_combination (pa c:ℝ)*hfix - (A:ℝ)*hpoly
  obtain ⟨hB,hC⟩ := irrational_linear (rootVal_irrational hD hs hc hb) _ _ cross
  have hB' : pa c*B = A*pb c a := sub_eq_zero.mp hB
  have hC' : pa c*C = A*pc c a := sub_eq_zero.mp hC
  obtain ⟨u,v,w,hbez⟩ := content_bezout c a
  let m := A*u+B*v+C*w
  have hFirst : (content c a:ℤ)*A=m*pa c := by
    unfold m
    linear_combination A*hbez - v*hB' - w*hC'
  have hpa : pa c ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (Nat.ne_of_gt hc))
  have hSecond : (content c a:ℤ)*B=m*pb c a := by
    apply mul_left_cancel₀ hpa
    linear_combination (content c a:ℤ)*hB' + pb c a*hFirst
  have hThird : (content c a:ℤ)*C=m*pc c a := by
    apply mul_left_cancel₀ hpa
    linear_combination (content c a:ℤ)*hC' + pc c a*hFirst
  exact ⟨m,hFirst,hSecond,hThird⟩

theorem polynomial_disc (c a : ℕ) :
    (pb c a:ℝ)^2 - 4*(pa c:ℝ)*(pc c a:ℝ) = 4*(c:ℝ)^2*((c:ℝ)^2-1) := by
  unfold pa pb pc
  push_cast
  ring

theorem fixing_disc (V : IM) (hd : V.det=1) :
    ((V 1 1-V 0 0 : ℤ):ℝ)^2 - 4*(V 1 0:ℝ)*((-V 0 1:ℤ):ℝ) =
      (V.trace:ℝ)^2-4 := by
  rw [Matrix.det_fin_two] at hd
  have hr : (V 0 0:ℝ)*(V 1 1:ℝ)-(V 0 1:ℝ)*(V 1 0:ℝ)=1 := by exact_mod_cast hd
  simp only [Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  push_cast
  linear_combination -4*hr

theorem root_trace_exclusion {D c b a : ℕ} (hD : 1<D) (hs : Squarefree D)
    (hp : Pell D c b) (hc : 1<c) (hb : 0<b) (hg : content c a<c)
    (V : IM) (hd : V.det=1) (lam : ℝ)
    (he : eigenAt (castMat V) (rootVal D c b a) lam) (hlam : 1 < |lam|)
    (htr : |(V.trace:ℝ)| ≤ 2*c) : False := by
  have hc₀ : 0<c := by omega
  obtain ⟨m,hA,hB,hC⟩ := content_scales_fixing hD hs hp hc₀ hb V lam he
  have hm : m ≠ 0 := by
    intro hz
    have hg' : (content c a:ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (content_pos hc₀ (a:=a)))
    have hfo : V 1 0=0 := by
      rw [hz,zero_mul] at hA
      exact (mul_eq_zero.mp hA).resolve_left hg'
    have htop : V 0 1=0 := by
      rw [hz,zero_mul] at hC
      exact neg_eq_zero.mp ((mul_eq_zero.mp hC).resolve_left hg')
    have hdiag : V 1 1 = V 0 0 := by
      rw [hz,zero_mul] at hB
      exact sub_eq_zero.mp ((mul_eq_zero.mp hB).resolve_left hg')
    have hd' := hd
    rw [Matrix.det_fin_two,hfo,htop,mul_zero,sub_zero,← hdiag,← sq] at hd'
    have hb := (eigenAt_iff ..).1 he
    have he' : (V 1 1:ℝ)=lam := by simpa [castMat,hfo] using hb.2
    have hsq : lam^2=1 := by rw [← he']; exact_mod_cast hd'
    have := sq_abs lam
    nlinarith [abs_nonneg lam]
  have hgpos : 0 < (content c a:ℝ) := by exact_mod_cast (content_pos hc₀ (a:=a))
  have hcR : 1 < (c:ℝ) := by exact_mod_cast hc
  have hgc : (content c a:ℝ)<c := by exact_mod_cast hg
  have htr₂ : (V.trace:ℝ)^2 ≤ 4*(c:ℝ)^2 := by
    rw [← sq_abs (V.trace:ℝ)]
    nlinarith [mul_nonneg (sub_nonneg.mpr htr) (show 0≤2*(c:ℝ)+|(V.trace:ℝ)| by positivity)]
  have hmult : (content c a:ℝ)^2*((V.trace:ℝ)^2-4) =
      (m:ℝ)^2 * (4*(c:ℝ)^2*((c:ℝ)^2-1)) := by
    have hA' : (content c a:ℝ)*(V 1 0:ℝ)=(m:ℝ)*(pa c:ℝ) := by exact_mod_cast hA
    have hB' : (content c a:ℝ)*((V 1 1-V 0 0 : ℤ):ℝ)=(m:ℝ)*(pb c a:ℝ) := by exact_mod_cast hB
    have hC' : (content c a:ℝ)*((-V 0 1:ℤ):ℝ)=(m:ℝ)*(pc c a:ℝ) := by exact_mod_cast hC
    rw [← fixing_disc V hd,← polynomial_disc c a]
    calc
      _ = ((content c a:ℝ)*((V 1 1-V 0 0 : ℤ):ℝ))^2 -
          4*((content c a:ℝ)*(V 1 0:ℝ))*((content c a:ℝ)*((-V 0 1:ℤ):ℝ)) := by ring
      _ = _ := by rw [hA',hB',hC']; ring
  have hm₂ : (1:ℝ) ≤ (m:ℝ)^2 := by
    have hh : (1:ℤ) ≤ m^2 := by
      have : 0 < m^2 := sq_pos_of_ne_zero hm
      omega
    exact_mod_cast hh
  have hdpos : 0<4*((c:ℝ)^2-1) := by nlinarith
  have hsq : (content c a:ℝ)^2 < (c:ℝ)^2 :=
    (sq_lt_sq₀ hgpos.le (by positivity)).mpr hgc
  have hlarge := mul_lt_mul_of_pos_right hsq hdpos
  have hsmall := mul_le_mul_of_nonneg_left (show (V.trace:ℝ)^2-4≤4*((c:ℝ)^2-1) by linarith) (sq_nonneg (content c a:ℝ))
  have hlower := mul_le_mul_of_nonneg_right hm₂ (mul_nonneg (by positivity : 0≤4*(c:ℝ)^2) (by nlinarith : 0≤(c:ℝ)^2-1))
  nlinarith

#print axioms rootVal_irrational
#print axioms content_scales_fixing
#print axioms root_trace_exclusion
end
end OSP.Chaos
