import CylinderFace
namespace OSP.Cylinder
noncomputable section

abbrev IJ := {ij : Fin 3 × Fin 3 // ij.1 ≠ ij.2}
abbrev Label := IJ × Fin 2 × Fin 2
def baseI (l : Label) : Fin 3 := l.1.val.1
def baseJ (l : Label) : Fin 3 := l.1.val.2
theorem base_ne (l : Label) : baseI l ≠ baseJ l := l.1.property
def sig (b : Fin 2) : ℝ := if b=0 then 1 else -1
theorem sig_sign (b : Fin 2) : sig b=1 ∨ sig b= -1 := by unfold sig; split <;> simp
def normal (l : Label) : V := sig l.2.1 • e (baseI l) + (s*sig l.2.2) • e (baseJ l)
def tv₀ (l : Label) : V := sig l.2.1 • e (baseI l)
def tv₁ (l : Label) : V := corner (baseI l) (baseJ l) (sig l.2.1) (sig l.2.2) 1
def tv₂ (l : Label) : V := corner (baseI l) (baseJ l) (sig l.2.1) (sig l.2.2) (-1)

def dot (x y : V) : ℝ := ∑ i, x i * y i
def cross3 (x y : V) : V :=
  fun z => if z=0 then x 1*y 2-x 2*y 1 else if z=1 then x 2*y 0-x 0*y 2 else x 0*y 1-x 1*y 0

theorem dot_normal (l : Label) (x : V) :
    dot (normal l) x = lin (baseI l) (baseJ l) (sig l.2.1) (sig l.2.2) x := by
  unfold dot normal lin
  simp [e, Pi.smul_apply, add_mul, Finset.sum_add_distrib, mul_assoc]

theorem normal_i (l : Label) : normal l (baseI l) = sig l.2.1 := by
  simp [normal,e,Pi.smul_apply,base_ne l]
theorem normal_j (l : Label) : normal l (baseJ l) = s*sig l.2.2 := by
  simp [normal,e,Pi.smul_apply,(base_ne l).symm]
theorem normal_else (l : Label) (i : Fin 3) (h₁ : i≠baseI l) (h₂ : i≠baseJ l) :
    normal l i = 0 := by simp [normal,e,Pi.smul_apply,h₁,h₂]

theorem normal_abs_one (l : Label) (i : Fin 3) : |normal l i| = 1 ↔ i=baseI l := by
  by_cases hi : i=baseI l
  · simp [hi,normal_i,sign_abs (sig_sign _)]
  · by_cases hj : i=baseJ l
    · rw [hj,normal_j,abs_mul,sign_abs (sig_sign _),abs_of_pos (show 0<s by norm_num [s]), mul_one]
      simp [s,(base_ne l).symm]
      norm_num
    · simp [hi,normal_else l i hi hj]

theorem normal_abs_s (l : Label) (i : Fin 3) : |normal l i| = s ↔ i=baseJ l := by
  by_cases hj : i=baseJ l
  · simp [hj,normal_j,abs_mul,abs_of_nonneg (show 0≤s by norm_num [s]),sign_abs (sig_sign _)]
  · by_cases hi : i=baseI l
    · simp [hi,normal_i,sign_abs (sig_sign _),s,base_ne l]
      norm_num
    · simp [hj,normal_else l i hi hj,s]
      norm_num

theorem sig_injective : Function.Injective sig := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (norm_num [sig] at h)

theorem normal_injective : Function.Injective normal := by
  intro l q h
  have hi : baseI l=baseI q := (normal_abs_one q _).mp
    (h ▸ (normal_abs_one l _).mpr rfl)
  have hj : baseJ l=baseJ q := (normal_abs_s q _).mp
    (h ▸ (normal_abs_s l _).mpr rfl)
  have ha : sig l.2.1 = sig q.2.1 := by
    calc
      _ = normal l (baseI l) := (normal_i l).symm
      _ = normal q (baseI l) := congrFun h _
      _ = _ := by rw [hi,normal_i]
  have hb : s*sig l.2.2 = s*sig q.2.2 := by
    calc
      _ = normal l (baseJ l) := (normal_j l).symm
      _ = normal q (baseJ l) := congrFun h _
      _ = _ := by rw [hj,normal_j]
  have hc : s≠0 := by norm_num [s]
  have hA := sig_injective ha
  have hB := sig_injective (mul_left_cancel₀ hc hb)
  exact Prod.ext (Subtype.ext (Prod.ext hi hj)) (Prod.ext hA hB)

theorem normal_nonzero (l : Label) : normal l≠0 := by
  intro h
  have H := (normal_abs_one l (baseI l)).mpr rfl
  rw [h] at H
  norm_num at H

theorem face_data (l : Label) :
    {x ∈ body | dot (normal l) x=1} = convexHull ℝ {tv₀ l,tv₁ l,tv₂ l} := by
  simp only [dot_normal,tv₀,tv₁,tv₂]
  exact exact_face (base_ne l) (third_distinct (base_ne l)).1
    (third_distinct (base_ne l)).2 (sig_sign _) (sig_sign _)

theorem body_normal_description : body = {x | ∀ l : Label, dot (normal l) x≤1} := by
  apply Set.Subset.antisymm
  · intro x hx l
    rw [dot_normal]
    exact body_lin_le (base_ne l) (sig_sign _) (sig_sign _) hx
  · intro x hx
    rw [actual_body]
    intro i j hij
    obtain ⟨g,hg,he⟩ := sign_choice x
    have E (k : Fin 3) : g k * x k = |x k| := by
      calc
        _ = g k * (g k * |x k|) := congrArg _ (he k).symm
        _ = _ := by rw [← mul_assoc,sign_sq (hg k),one_mul]
    have hSig (k : Fin 3) : ∃ r : Fin 2, sig r=g k := by
      rcases hg k with e|e
      · exact ⟨0,by simp [sig,e]⟩
      · exact ⟨1,by simp [sig,e]⟩
    obtain ⟨a,ha⟩ := hSig i
    obtain ⟨b,hb⟩ := hSig j
    have H := hx (⟨(i,j),hij⟩,a,b)
    rw [dot_normal] at H
    change lin i j (sig a) (sig b) x ≤ 1 at H
    unfold lin at H
    rw [ha,hb,mul_assoc,E i,E j] at H
    exact H

theorem card_labels : Fintype.card Label = 24 := by decide

#print axioms face_data
#print axioms body_normal_description
end
end OSP.Cylinder
