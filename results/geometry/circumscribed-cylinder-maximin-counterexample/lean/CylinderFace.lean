import CylinderBody
namespace OSP.Cylinder
noncomputable section

def third (i j : Fin 3) : Fin 3 := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
theorem third_distinct {i j : Fin 3} (h : i≠j) : i≠third i j ∧ j≠third i j := by
  revert i j
  decide

def lin (i j : Fin 3) (a b : ℝ) (x : V) : ℝ := a*x i + s*b*x j

def corner (i j : Fin 3) (a b c : ℝ) : V :=
  fun l => if l=i then t*a else if l=j then t*b else t*c

def tri (i j : Fin 3) (a b : ℝ) : Set V :=
  convexHull ℝ {a • e i, corner i j a b 1,corner i j a b (-1)}

theorem sign_abs {a : ℝ} (ha : a=1 ∨ a= -1) : |a|=1 := by rcases ha with h|h <;> rw [h] <;> norm_num
theorem sign_sq {a : ℝ} (ha : a=1 ∨ a= -1) : a*a=1 := by rcases ha with h|h <;> rw [h] <;> norm_num

theorem signed_le_abs {a : ℝ} (ha : a=1 ∨ a= -1) (x : ℝ) : a*x ≤ |x| := by
  rcases ha with h|h
  · simpa [h] using le_abs_self x
  · simpa [h] using neg_le_abs x

theorem body_lin_le {i j : Fin 3} (hij : i≠j) {a b : ℝ}
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) {x : V} (hx : x ∈ body) :
    lin i j a b x ≤ 1 := by
  have h := body_subset_halfspaces hx i j hij
  have hs : 0 ≤ s := by norm_num [s]
  simpa [lin,mul_assoc] using (add_le_add (signed_le_abs ha (x i)) (mul_le_mul_of_nonneg_left (signed_le_abs hb (x j)) hs)).trans h

theorem corner_in_body (i j : Fin 3) {a b c : ℝ}
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) :
    corner i j a b c ∈ body := by
  apply cube_mem_body
  intro l
  unfold corner
  have ht : 0 ≤ t := by norm_num [t]
  split
  · rw [abs_mul,abs_of_nonneg ht,sign_abs ha,mul_one]
  · split
    · rw [abs_mul,abs_of_nonneg ht,sign_abs hb,mul_one]
    · rw [abs_mul,abs_of_nonneg ht,sign_abs hc,mul_one]

theorem sign_face_coords {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    {a b : ℝ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) {x : V}
    (hx : x ∈ body) (hEq : lin i j a b x=1) :
    a*x i = |x i| ∧ b*x j = |x j| ∧ |x k| ≤ |x j| ∧ |x j| ≤ t ∧
      |x i| = 1-s*|x j| := by
  have hH := body_subset_halfspaces hx
  have hi := signed_le_abs ha (x i)
  have hj := signed_le_abs hb (x j)
  have h1 := hH i j hij
  have h2 := hH j i hij.symm
  have h3 := hH i k hik
  unfold lin s at hEq
  unfold s at h1 h2 h3
  unfold s t
  have hh : |x i| + (3/4:ℝ)*|x j|=1 := by linarith
  refine ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem exact_face {i j k : Fin 3} (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    {a b : ℝ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    {x ∈ body | lin i j a b x=1} = tri i j a b := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx,he⟩
    obtain ⟨hi,hj,hlo,htop,hei⟩ := sign_face_coords hij hik hjk ha hb hx he
    let w : Fin 3 → ℝ := ![1-|x j|/t,(|x j|+x k)/(2*t),(|x j|-x k)/(2*t)]
    let f : Fin 3 → V := ![a • e i,corner i j a b 1,corner i j a b (-1)]
    have ht : 0 < t := by norm_num [t]
    have hm : ∑ q : Fin 3, w q • f q ∈ tri i j a b := (convex_convexHull ℝ _).sum_mem (t:=Finset.univ) (by
      intro q _
      fin_cases q
      · exact sub_nonneg.mpr ((div_le_iff₀ ht).2 (by simpa using htop))
      · exact div_nonneg (by linarith [neg_le_abs (x k)]) (by positivity)
      · exact div_nonneg (by linarith [le_abs_self (x k)]) (by positivity)) (by
      simp [Fin.sum_univ_three,w,t]; ring) (by
      intro q _
      apply subset_convexHull ℝ
      fin_cases q <;> simp [f])
    have hxi : a*|x i|=x i := by rw [← hi,← mul_assoc,sign_sq ha,one_mul]
    have hxj : b*|x j|=x j := by rw [← hj,← mul_assoc,sign_sq hb,one_mul]
    have hrepr : ∑ q : Fin 3, w q • f q = x := by
      ext l
      simp [Fin.sum_univ_three,w,f,corner,e,Pi.smul_apply]
      rcases fin3_exhaust i j k hij hik hjk l with hl|hl|hl
      · simp [hl]
        calc
          _ = a*(1-s*|x j|) := by unfold s t; ring
          _ = _ := by rw [← hei,hxi]
      · simp [hl,hij.symm]
        calc
          _ = b*|x j| := by unfold t; ring
          _ = _ := hxj
      · simp [hl,hik.symm,hjk.symm,t]
        ring
    rwa [hrepr] at hm
  · apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl
      · refine ⟨axes_mem_body ha,?_⟩
        simp [lin,e,hij.symm,Pi.smul_apply,sign_sq ha]
      · refine ⟨corner_in_body i j ha hb (Or.inl rfl),?_⟩
        simp [lin,corner,hij.symm,t,s]
        nlinarith [sign_sq ha,sign_sq hb]
      · refine ⟨corner_in_body i j ha hb (Or.inr rfl),?_⟩
        simp [lin,corner,hij.symm,t,s]
        nlinarith [sign_sq ha,sign_sq hb]
    · intro x hx y hy p q hp hq hpq
      refine ⟨(convex_convexHull ℝ _) hx.1 hy.1 hp hq hpq,?_⟩
      change lin i j a b (p • x + q • y) = 1
      have hlin : lin i j a b (p • x+q • y) =
          p*lin i j a b x+q*lin i j a b y := by simp [lin,Pi.smul_apply]; ring
      rw [hlin,hx.2,hy.2]
      linarith

#print axioms exact_face
end
end OSP.Cylinder
