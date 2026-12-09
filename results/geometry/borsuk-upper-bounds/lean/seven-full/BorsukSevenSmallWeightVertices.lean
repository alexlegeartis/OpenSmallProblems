import BorsukEightCoarseVertex

namespace BorsukEightCoarseCheck
open BorsukEightWidthPatterns (point vertex_energy)
open BorsukSevenWidthSimplex (centeredEnergy)
local notation "en" => BorsukEightWidthPatterns.energy

private theorem line_lt {u u₁ x y t a b c B : ℝ} (hu₁ : 0 < u₁) (hu : 0 ≤ u) (hU : u ≤ u₁)
    (h₀ : en x y t < B) (h₁ : en (x+u₁*a) (y+u₁*b) (t+u₁*c) < B) :
    en (x+u*a) (y+u*b) (t+u*c) < B := by
  have eq : u/u₁*u₁ = u := div_mul_cancel₀ _ hu₁.ne'
  have he := BorsukEightWidthPatterns.energy_affine_lt_of_endpoints
    (v := u/u₁) (a := u₁*a) (b := u₁*b) (c := u₁*c)
    (div_nonneg hu hu₁.le) ((div_le_one hu₁).2 hU) h₀ h₁
  simp only [← mul_assoc, eq] at he
  exact he

noncomputable def smallForms (A V u : ℝ) : List ℝ :=
  [en (-u) (-u) (-u), en (-u+(A*u+V)) (-u) (-u),
    en (-u-V) (-u) (-u), en (-u+(A*u+V)-V) (-u) (-u),
    en (-u+(A*u+V)) (-u-V) (-u)]

private theorem endpoint_forms {A V U u : ℚ} (h : endpointOK A V U u = true) (hU : 0 ≤ U) :
    ∀ x ∈ smallForms A V u, x < 1 - Real.sqrt (U : ℝ) := by
  intro x hx
  simp only [smallForms, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h₀ | h₁ | h₂ | h₃ | h₄ <;> subst x
  · simpa using endpointOK_real h hU (x := 0) (y := 0) (by simp [differences])
  · simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_zero, add_zero] using
      endpointOK_real h hU (x := A*u+V) (y := 0) (by simp [differences])
  · simpa only [Rat.cast_neg, Rat.cast_zero, add_zero, sub_eq_add_neg] using
      endpointOK_real h hU (x := -V) (y := 0) (by simp [differences])
  · have h := endpointOK_real h hU (x := A*u+V-V) (y := 0) (by simp [differences])
    push_cast at h
    simpa only [add_zero, add_sub_assoc] using h
  · simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_neg, sub_eq_add_neg] using
      endpointOK_real h hU (x := A*u+V) (y := -V) (by simp [differences])

private theorem forms_between {A V u U₁ B : ℝ} (hU₁ : 0 < U₁) (hu : 0 ≤ u) (hu' : u ≤ U₁)
    (h0 : ∀ x ∈ smallForms A V 0, x < B) (h1 : ∀ x ∈ smallForms A V U₁, x < B) :
    ∀ x ∈ smallForms A V u, x < B := by
  intro x hx
  simp only [smallForms, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with g | g | g | g | g <;> subst x
  · convert line_lt hU₁ hu hu' (x:=0) (y:=0) (t:=0) (a := -1) (b := -1) (c := -1) ?_ ?_ using 1 <;> try ring_nf
    · exact h0 _ (by simp [smallForms])
    · apply h1
      simp [smallForms]
  · have a0 := h0 _ (show en (-0+(A*0+V)) (-0) (-0) ∈ smallForms A V 0 by simp [smallForms])
    have a1 := h1 _ (show en (-U₁+(A*U₁+V)) (-U₁) (-U₁) ∈ smallForms A V U₁ by simp [smallForms])
    convert line_lt hU₁ hu hu' (x:=V) (y:=0) (t:=0) (a := A-1) (b := -1) (c := -1) (by simpa using a0) ?_ using 1 <;> try ring_nf
    convert a1 using 2 <;> try ring
  · have a0 := h0 _ (show en (-0-V) (-0) (-0) ∈ smallForms A V 0 by simp [smallForms])
    have a1 := h1 _ (show en (-U₁-V) (-U₁) (-U₁) ∈ smallForms A V U₁ by simp [smallForms])
    convert line_lt hU₁ hu hu' (x := -V) (y:=0) (t:=0) (a := -1) (b := -1) (c := -1) (by simpa using a0) ?_ using 1 <;> try ring_nf
    convert a1 using 2 <;> try ring
  · have a0 := h0 _ (show en (-0+(A*0+V)-V) (-0) (-0) ∈ smallForms A V 0 by simp [smallForms])
    have a1 := h1 _ (show en (-U₁+(A*U₁+V)-V) (-U₁) (-U₁) ∈ smallForms A V U₁ by simp [smallForms])
    convert line_lt hU₁ hu hu' (x:=0) (y:=0) (t:=0) (a := A-1) (b := -1) (c := -1) (by simpa using a0) ?_ using 1 <;> try ring_nf
    convert a1 using 2 <;> try ring
  · have a0 := h0 _ (show en (-0+(A*0+V)) (-0-V) (-0) ∈ smallForms A V 0 by simp [smallForms])
    have a1 := h1 _ (show en (-U₁+(A*U₁+V)) (-U₁-V) (-U₁) ∈ smallForms A V U₁ by simp [smallForms])
    convert line_lt hU₁ hu hu' (x:=V) (y := -V) (t:=0) (a := A-1) (b := -1) (c := -1) (by simpa using a0) ?_ using 1 <;> try ring_nf
    convert a1 using 2 <;> try ring

theorem all_vertices_at {A V U U₁ : ℚ} {u : ℝ} (h0 : endpointOK A V U 0 = true)
    (h1 : endpointOK A V U U₁ = true) (hU₁ : (0:ℝ)<U₁) (hU : 0 ≤ U) (hu₀ : 0 ≤ u) (hu₁ : u ≤ U₁)
    (i j : Fin 8) :
    2 * centeredEnergy (point i j ((A : ℝ)*u+V) V u) < 1 - Real.sqrt (U : ℝ) := by
  rw [vertex_energy]
  have hf := forms_between (A := (A : ℝ)) (V := (V : ℝ)) hU₁
    hu₀ hu₁ (by simpa using endpoint_forms h0 hU) (by simpa using endpoint_forms h1 hU)
  refine hf _ ?_
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> by_cases hij : i.val = j.val <;>
    simp [BorsukEightWidthPatterns.first, BorsukEightWidthPatterns.negFirst,
      BorsukEightWidthPatterns.negSecond, smallForms, hi, hj, hij]

#print axioms all_vertices_at
end BorsukEightCoarseCheck
