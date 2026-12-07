import Mathlib.Analysis.ConstantSpeed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import BellmanRhombus
import BellmanGenericArc

open Set
namespace OSP.BellmanRhombus

abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def coordinates (p : Plane) : Pt ℝ := (p.ofLp 0,p.ofLp 1)
noncomputable def vector (p : Pt ℝ) : Plane := WithLp.toLp 2 ![p.1,p.2]

@[simp] theorem coordinates_vector (p : Pt ℝ) : coordinates (vector p) = p := by
  rcases p with ⟨x,y⟩
  rfl

theorem dist_sq_coordinates (x y : Plane) :
    dist x y ^ 2 = distanceSquared (coordinates x) (coordinates y) := by
  rw [PiLp.dist_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  simp only [coordinates,distanceSquared,pow_two]

theorem dist_le_iff_coordinates (x y : Plane) {k : ℝ} (hk : 0 ≤ k) :
    dist x y ≤ k ↔ distanceSquared (coordinates x) (coordinates y) ≤ k*k := by
  rw [← dist_sq_coordinates]
  constructor <;> intro h <;> nlinarith [dist_nonneg (x := x) (y := y)]

abbrev parameterInterval : Set ℝ := Icc 0 1
noncomputable def arcLength (f : ℝ → Plane) : ℝ :=
  (eVariationOn f parameterInterval).toReal

def ArcFits (s c : ℝ) (f : ℝ → Plane) : Prop :=
  ∃ F : Placement ℝ, ∀ x ∈ parameterInterval, rhombus s c (placed F (coordinates (f x)))

def ActualEscape (s c ell : ℝ) : Prop :=
  ∃ f : ℝ → Plane, ContinuousOn f parameterInterval ∧
    BoundedVariationOn f parameterInterval ∧ arcLength f = ell ∧ ¬ ArcFits s c f

theorem equivalentFits {s c ell : ℝ} {p : ℝ → Pt ℝ} {f : ℝ → Plane}
    (h : coordinates '' (f '' parameterInterval) = p '' Icc 0 ell) :
    ArcFits s c f ↔ Fits s c ell p := by
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨F,fun t ht hte => ?_⟩
    have ht' : p t ∈ p '' Icc 0 ell := ⟨t,⟨ht,hte⟩,rfl⟩
    rw [← h] at ht'
    obtain ⟨_,⟨u,hu,rfl⟩,e⟩ := ht'
    rw [← e]
    exact hF u hu
  · rintro ⟨F,hF⟩
    refine ⟨F,fun t ht => ?_⟩
    have ht' : coordinates (f t) ∈ coordinates '' (f '' parameterInterval) :=
      ⟨f t,⟨t,ht,rfl⟩,rfl⟩
    rw [h] at ht'
    obtain ⟨u,hu,e⟩ := ht'
    rw [← e]
    exact hF u hu.1 hu.2

theorem actualIntoBudget {s c ell : ℝ} (h : ActualEscape s c ell) : EscapeBudget s c ell := by
  obtain ⟨f,hc,hv,he,hn⟩ := h
  obtain ⟨g,hLip,hImg⟩ := interval_trace_reparam_public f hc hv
  change (∀ ⦃a b : ℝ⦄, a ∈ Icc 0 (arcLength f) → b ∈ Icc 0 (arcLength f) → a ≤ b →
       edist (g a) (g b) ≤ ENNReal.ofReal (b-a)) at hLip
  change g '' Icc 0 (arcLength f) = f '' parameterInterval at hImg
  rw [he] at hLip hImg
  let p : ℝ → Pt ℝ := coordinates ∘ g
  have hIm : coordinates '' (f '' parameterInterval) = p '' Icc 0 ell := by
    rw [← hImg]
    exact Set.image_image coordinates g _
  have hl : 0 ≤ ell := he ▸ ENNReal.toReal_nonneg
  refine ⟨hl,p,?_,fun hf => hn ((equivalentFits hIm).2 hf)⟩
  intro a b ha hab hb
  have hh := hLip ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab
  rw [edist_dist] at hh
  exact (dist_le_iff_coordinates _ _ (sub_nonneg.mpr hab)).1
    ((ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).1 hh)

theorem pathAsArc {ell : ℝ} (hl : 0 ≤ ell) (p : ℝ → Pt ℝ) (hp : PathBound ell p) :
    ∃ f : ℝ → Plane, ContinuousOn f parameterInterval ∧ BoundedVariationOn f parameterInterval ∧
      arcLength f ≤ ell ∧ coordinates '' (f '' parameterInterval) = p '' Icc 0 ell := by
  let f : ℝ → Plane := fun t => vector (p (ell*t))
  have ht : ∀ t ∈ parameterInterval, 0 ≤ ell*t ∧ ell*t ≤ ell := by
    intro t ht
    exact ⟨mul_nonneg hl ht.1, by simpa using mul_le_mul_of_nonneg_left ht.2 hl⟩
  have ord : ∀ a ∈ parameterInterval, ∀ b ∈ parameterInterval, a ≤ b →
      dist (f a) (f b) ≤ ell * (b-a) := by
    intro a ha b hb hab
    have he : ell*b-ell*a = ell*(b-a) := by ring
    have hpb := hp (ell*a) (ell*b) (ht a ha).1 (mul_le_mul_of_nonneg_left hab hl) (ht b hb).2
    apply (dist_le_iff_coordinates _ _ (mul_nonneg hl (sub_nonneg.mpr hab))).2
    simpa only [f, coordinates_vector, ← he] using hpb
  let K : NNReal := ⟨ell,hl⟩
  have hLip : LipschitzOnWith K f parameterInterval := by
    apply lipschitzOnWith_iff_dist_le_mul.2
    intro a ha b hb
    change dist (f a) (f b) ≤ ell * dist a b
    rcases le_total a b with hab | hba
    · simpa only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using ord a ha b hb hab
    · rw [dist_comm (f a) (f b)]
      simpa only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hba)] using ord b hb a ha hba
  have hV := hLip.comp_eVariationOn_le (g := id) (fun _ hx => hx : MapsTo id parameterInterval parameterInterval)
  have hV' : eVariationOn f parameterInterval ≤ (K : ENNReal) := by
    simpa only [parameterInterval, Function.comp_id, eVariationOn_id_Icc, sub_zero,
      ENNReal.ofReal_one, mul_one] using hV
  have hfin : eVariationOn f parameterInterval ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top hV'
  refine ⟨f,hLip.continuousOn,hfin,?_,?_⟩
  · change (eVariationOn f parameterInterval).toReal ≤ ell
    exact ENNReal.toReal_mono ENNReal.coe_ne_top hV'
  · apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨t,ht',rfl⟩,rfl⟩
      exact ⟨ell*t,ht t ht',by simp [f]⟩
    · rintro _ ⟨t,ht',rfl⟩
      by_cases hzero : ell=0
      · have et : t=0 := le_antisymm (hzero ▸ ht'.2) ht'.1
        exact ⟨f 0,⟨0,⟨le_rfl,zero_le_one⟩,rfl⟩,by simp [f,et]⟩
      · have hp' : 0<ell := lt_of_le_of_ne hl (Ne.symm hzero)
        have hq : t/ell ∈ parameterInterval :=
          ⟨div_nonneg ht'.1 hl,(div_le_iff₀ hp').2 (by simpa using ht'.2)⟩
        have he : ell*(t/ell)=t := by field_simp
        exact ⟨f (t/ell),⟨_,hq,rfl⟩,by simp [f,he]⟩

theorem budgetYieldsActual {s c ell : ℝ} (h : EscapeBudget s c ell) :
    ∃ a ≤ ell, ActualEscape s c a := by
  obtain ⟨hl,p,hp,hn⟩ := h
  obtain ⟨f,hc,hv,hb,hi⟩ := pathAsArc hl p hp
  exact ⟨arcLength f,hb,f,hc,hv,rfl,fun hf => hn ((equivalentFits hi).1 hf)⟩

theorem actualInfimumIff (s c b : ℝ) :
    InfimumOf (ActualEscape s c) b ↔ InfimumOf (EscapeBudget s c) b := by
  have h : ∀ q : ℝ, (∀ a, ActualEscape s c a → q≤a) ↔
                      (∀ ell, EscapeBudget s c ell → q≤ell) := by
    intro q
    constructor
    · intro h ell he
      obtain ⟨a,ha,hea⟩ := budgetYieldsActual he
      exact (h a hea).trans ha
    · intro h a ha
      exact h a (actualIntoBudget ha)
  unfold InfimumOf
  simp only [h]

/-- Gerriets–Poole, the 60 degree unit-long-diagonal cover, in its
at-most-one arclength form. The geometric theorem is a named input. -/
def GerrietsPoole60 : Prop :=
  ∀ f : ℝ → Plane, ContinuousOn f parameterInterval →
    BoundedVariationOn f parameterInterval → arcLength f ≤ 1 →
    ArcFits (Real.sin (Real.pi/6)) (Real.cos (Real.pi/6)) f

theorem linnormalCover (h : GerrietsPoole60) :
    PooleGerriets (Real.sin (Real.pi/6)) (Real.cos (Real.pi/6)) := by
  intro p hp
  obtain ⟨f,hc,hv,hl,hi⟩ := pathAsArc zero_le_one p hp
  exact (equivalentFits hi).1 (h f hc hv hl)

theorem bellman_real_normalized_threshold (α : ℝ) (ha : 0<α) (hA : α≤Real.pi/2)
    (cover : GerrietsPoole60) :
    let s := Real.sin (α/2)
    let c := Real.cos (α/2)
    let r := s/(1+s)
    (InfimumOf (ActualEscape s c) 1 ↔ Real.pi/3 ≤ α) ∧
    (α<Real.pi/3 → ∀ M, 3*r<M → ∃ ell, ActualEscape s c ell ∧ ell<M) := by
  dsimp only
  let s := Real.sin (α/2)
  let c := Real.cos (α/2)
  let s60 := Real.sin (Real.pi/6)
  let c60 := Real.cos (Real.pi/6)
  let r := s/(1+s)
  have hp := Real.pi_pos
  have sp : 0<s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have memA : α/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith⟩
  have memB : Real.pi/2-α/2 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith⟩
  have mem60 : Real.pi/6 ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨by linarith,by linarith⟩
  have sc : s≤c := by
    have h := Real.strictMonoOn_sin.monotoneOn memA memB (by linarith)
    simpa only [Real.sin_pi_div_two_sub] using h
  have hu : s*s+c*c=1 := by simpa [s,c,pow_two] using Real.sin_sq_add_cos_sq (α/2)
  have h60 : s60*s60+c60*c60=1 := by
    simpa [s60,c60,pow_two] using Real.sin_sq_add_cos_sq (Real.pi/6)
  have hh : 2*s60=1 := by norm_num [s60,Real.sin_pi_div_six]
  have cp : 0≤c60 := Real.cos_nonneg_of_mem_Icc mem60
  have hr : r*(1+s)=s := div_mul_cancel₀ _ (by positivity)
  have ht : 2*(r/2)=r := by ring
  have inv : ∀ a : ℝ, 0<a → ∃ q : ℝ, a*q=1 := fun a ha => ⟨a⁻¹,mul_inv_cancel₀ ha.ne'⟩
  have H := bellman_rhombus_threshold s c s60 c60 r (r/2) sp sc hu h60 hh cp hr ht inv
    (linnormalCover cover)
  have high : Real.pi/3≤α → 1≤2*s := by
    intro ha
    have h := Real.strictMonoOn_sin.monotoneOn mem60 memA (by linarith)
    rw [Real.sin_pi_div_six] at h
    change 1≤2*Real.sin (α/2)
    linarith
  have low : α<Real.pi/3 → 2*s<1 := by
    intro ha
    have h := Real.strictMonoOn_sin memA mem60 (by linarith)
    rw [Real.sin_pi_div_six] at h
    change 2*Real.sin (α/2)<1
    linarith
  have acute : α<Real.pi/3 → ∀ M, 3*r<M → ∃ ell, ActualEscape s c ell ∧ ell<M := by
    intro ha M hM
    obtain ⟨b,hb,hbM⟩ := (H.2 (low ha)).2 M hM
    obtain ⟨a,hab,haa⟩ := budgetYieldsActual hb
    exact ⟨a,haa,hab.trans_lt hbM⟩
  change (InfimumOf (ActualEscape s c) 1 ↔ Real.pi/3 ≤ α) ∧ _
  refine ⟨⟨?_,?_⟩,acute⟩
  · intro hi
    by_contra hn
    have hα := lt_of_not_ge hn
    obtain ⟨a,haa,ha1⟩ := acute hα 1 (H.2 (low hα)).1
    exact (not_lt_of_ge (hi.1 a haa)) ha1
  · intro h
    exact (actualInfimumIff s c 1).2 (H.1 (high h)).1

#print axioms bellman_real_normalized_threshold
/-- The physical rhombus with long diagonal D. -/
def scaledRhombus (s c D : ℝ) (p : Pt ℝ) : Prop :=
  rhombus s c (p.1/D,p.2/D)

def ScaledFits (s c D ell : ℝ) (p : ℝ → Pt ℝ) : Prop :=
  ∃ F : Placement ℝ, ∀ t, 0≤t → t≤ell → scaledRhombus s c D (placed F (p t))

def ScaledBudget (s c D ell : ℝ) : Prop :=
  0≤ell ∧ ∃ p, PathBound ell p ∧ ¬ ScaledFits s c D ell p

def ScaledArcFits (s c D : ℝ) (f : ℝ → Plane) : Prop :=
  ∃ F : Placement ℝ, ∀ x ∈ parameterInterval,
    scaledRhombus s c D (placed F (coordinates (f x)))

def ScaledActual (s c D ell : ℝ) : Prop :=
  ∃ f : ℝ → Plane, ContinuousOn f parameterInterval ∧ BoundedVariationOn f parameterInterval ∧
    arcLength f = ell ∧ ¬ ScaledArcFits s c D f

private noncomputable def spatialDiv (D : ℝ) (p : Pt ℝ) : Pt ℝ := (p.1/D,p.2/D)
private noncomputable def normalizePath (D : ℝ) (p : ℝ → Pt ℝ) (t : ℝ) : Pt ℝ :=
  spatialDiv D (p (D*t))

private theorem normalizeBound {D ell : ℝ} (hD : 0<D) {p : ℝ → Pt ℝ}
    (hp : PathBound ell p) : PathBound (ell/D) (normalizePath D p) := by
  intro a b ha hab hb
  have h := hp (D*a) (D*b) (mul_nonneg hD.le ha)
    (mul_le_mul_of_nonneg_left hab hD.le) (by nlinarith [(le_div_iff₀ hD).1 hb])
  have hpos : 0<D*D := mul_pos hD hD
  have hx : distanceSquared (normalizePath D p a) (normalizePath D p b) * (D*D) =
      distanceSquared (p (D*a)) (p (D*b)) := by
    simp only [normalizePath, spatialDiv, distanceSquared]
    field_simp
  refine (le_of_mul_le_mul_right ?_ hpos)
  rw [hx]
  have H : (D*b-D*a)*(D*b-D*a) = ((b-a)*(b-a))*(D*D) := by ring
  exact h.trans_eq H

private def placementScaled (D : ℝ) (F : Placement ℝ) : Placement ℝ :=
  { F with loc := (D*F.loc.1,D*F.loc.2) }

private theorem placed_scaled (D : ℝ) (hD : D ≠ 0) (F : Placement ℝ) (p : Pt ℝ) :
    spatialDiv D (placed (placementScaled D F) p) = placed F (spatialDiv D p) := by
  apply Prod.ext <;> simp only [spatialDiv,placed,placementScaled,dot] <;> field_simp

private theorem normalizeFits {s c D ell : ℝ} (hD : 0<D) (p : ℝ → Pt ℝ) :
    ScaledFits s c D ell p ↔ Fits s c (ell/D) (normalizePath D p) := by
  constructor
  · rintro ⟨F,hF⟩
    let G := placementScaled D⁻¹ F
    have hGF : placementScaled D G = F := by
      rcases F with ⟨r0,r1,⟨x,y⟩,h0,h1,h2⟩
      simp [G,placementScaled, hD.ne']
    refine ⟨G,?_⟩
    intro t ht he
    have hm : D*t≤ell := by
      have he' := (le_div_iff₀ hD).1 he
      simpa only [mul_comm t D] using he'
    have hp := hF (D*t) (mul_nonneg hD.le ht) hm
    change rhombus s c (spatialDiv D (placed F (p (D*t)))) at hp
    rw [← hGF, placed_scaled D hD.ne'] at hp
    exact hp
  · rintro ⟨F,hF⟩
    refine ⟨placementScaled D F,?_⟩
    intro t ht he
    have hp := hF (t/D) (div_nonneg ht hD.le) (div_le_div_of_nonneg_right he hD.le)
    have hcancel : D*(t/D)=t := by field_simp
    change rhombus s c (spatialDiv D (placed (placementScaled D F) (p t)))
    rw [placed_scaled D hD.ne']
    simpa only [normalizePath, hcancel] using hp

theorem scaledBudget_iff {s c D ell : ℝ} (hD : 0<D) :
    ScaledBudget s c D ell ↔ EscapeBudget s c (ell/D) := by
  constructor
  · rintro ⟨he,p,hp,hn⟩
    exact ⟨div_nonneg he hD.le,normalizePath D p,normalizeBound hD hp,
      fun h => hn ((normalizeFits hD p).2 h)⟩
  · rintro ⟨he,q,hq,hn⟩
    let p := normalizePath (D⁻¹) q
    have hi : 0<D⁻¹ := inv_pos.mpr hD
    have hD0 : D≠0 := hD.ne'
    have he' : ell/D/D⁻¹=ell := by field_simp
    have hP : PathBound ell p := by
      simpa only [he'] using normalizeBound hi hq
    have hback : normalizePath D p = q := by
      ext t <;> simp [p,normalizePath,spatialDiv,hD0]
    have he0 : 0≤ell := by
      have h := (le_div_iff₀ hD).1 he
      simpa only [zero_mul] using h
    refine ⟨he0,p,hP,?_⟩
    intro hf
    have hg := (normalizeFits hD p).1 hf
    rw [hback] at hg
    exact hn hg

theorem equivalentScaledFits {s c D ell : ℝ} {p : ℝ → Pt ℝ} {f : ℝ → Plane}
    (h : coordinates '' (f '' parameterInterval) = p '' Icc 0 ell) :
    ScaledArcFits s c D f ↔ ScaledFits s c D ell p := by
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨F,fun t ht hte => ?_⟩
    have ht' : p t ∈ p '' Icc 0 ell := ⟨t,⟨ht,hte⟩,rfl⟩
    rw [← h] at ht'
    obtain ⟨_,⟨u,hu,rfl⟩,e⟩ := ht'
    rw [← e]
    exact hF u hu
  · rintro ⟨F,hF⟩
    refine ⟨F,fun t ht => ?_⟩
    have ht' : coordinates (f t) ∈ coordinates '' (f '' parameterInterval) :=
      ⟨f t,⟨t,ht,rfl⟩,rfl⟩
    rw [h] at ht'
    obtain ⟨u,hu,e⟩ := ht'
    rw [← e]
    exact hF u hu.1 hu.2

theorem scaledActualIntoBudget {s c D ell : ℝ} (h : ScaledActual s c D ell) : ScaledBudget s c D ell := by
  obtain ⟨f,hc,hv,he,hn⟩ := h
  obtain ⟨g,hLip,hImg⟩ := interval_trace_reparam_public f hc hv
  change (∀ ⦃a b : ℝ⦄, a ∈ Icc 0 (arcLength f) → b ∈ Icc 0 (arcLength f) → a ≤ b →
       edist (g a) (g b) ≤ ENNReal.ofReal (b-a)) at hLip
  change g '' Icc 0 (arcLength f) = f '' parameterInterval at hImg
  rw [he] at hLip hImg
  let p : ℝ → Pt ℝ := coordinates ∘ g
  have hIm : coordinates '' (f '' parameterInterval) = p '' Icc 0 ell := by
    rw [← hImg]
    exact Set.image_image coordinates g _
  have hl : 0 ≤ ell := he ▸ ENNReal.toReal_nonneg
  refine ⟨hl,p,?_,fun hf => hn ((equivalentScaledFits hIm).2 hf)⟩
  intro a b ha hab hb
  have hh := hLip ⟨ha,hab.trans hb⟩ ⟨ha.trans hab,hb⟩ hab
  rw [edist_dist] at hh
  exact (dist_le_iff_coordinates _ _ (sub_nonneg.mpr hab)).1
    ((ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).1 hh)

theorem scaledBudgetYieldsActual {s c D ell : ℝ} (h : ScaledBudget s c D ell) :
    ∃ a ≤ ell, ScaledActual s c D a := by
  obtain ⟨hl,p,hp,hn⟩ := h
  obtain ⟨f,hc,hv,hb,hi⟩ := pathAsArc hl p hp
  exact ⟨arcLength f,hb,f,hc,hv,rfl,fun hf => hn ((equivalentScaledFits hi).1 hf)⟩

theorem scaledActualInfimumIff (s c D b : ℝ) :
    InfimumOf (ScaledActual s c D) b ↔ InfimumOf (ScaledBudget s c D) b := by
  have h : ∀ q : ℝ, (∀ a, ScaledActual s c D a → q≤a) ↔
                      (∀ ell, ScaledBudget s c D ell → q≤ell) := by
    intro q
    constructor
    · intro h ell he
      obtain ⟨a,ha,hea⟩ := scaledBudgetYieldsActual he
      exact (h a hea).trans ha
    · intro h a ha
      exact h a (scaledActualIntoBudget ha)
  unfold InfimumOf
  simp only [h]



theorem scale_infimum_budget {s c D b : ℝ} (hD : 0<D) :
    InfimumOf (ScaledBudget s c D) (D*b) ↔ InfimumOf (EscapeBudget s c) b := by
  have transfer (x : ℝ) : ScaledBudget s c D (D*x) ↔ EscapeBudget s c x := by
    rw [scaledBudget_iff hD]
    have he : D*x/D=x := by field_simp
    rw [he]
  have lower (t : ℝ) :
      (∀ x, ScaledBudget s c D x → D*t≤x) ↔ (∀ y, EscapeBudget s c y → t≤y) := by
    constructor
    · intro h y hy
      exact le_of_mul_le_mul_left (h _ ((transfer y).2 hy)) hD
    · intro h x hx
      have h' := (le_div_iff₀ hD).1 (h _ ((scaledBudget_iff hD).1 hx))
      simpa only [mul_comm t D] using h'
  constructor
  · intro h
    refine ⟨(lower b).1 h.1,fun a ha => ?_⟩
    exact le_of_mul_le_mul_left (h.2 _ ((lower a).2 ha)) hD
  · intro h
    refine ⟨(lower b).2 h.1, fun a ha => ?_⟩
    have he : D*(a/D)=a := by field_simp
    have hlow : ∀ x, ScaledBudget s c D x → D*(a/D)≤x := by simpa only [he] using ha
    have hb := h.2 (a/D) ((lower (a/D)).1 hlow)
    have hh := mul_le_mul_of_nonneg_left hb hD.le
    simpa only [he] using hh

theorem bellman_real_threshold (α D : ℝ) (ha : 0<α) (hA : α≤Real.pi/2) (hD : 0<D)
    (cover : GerrietsPoole60) :
    let s := Real.sin (α/2)
    let c := Real.cos (α/2)
    let r := s/(1+s)
    (InfimumOf (ScaledActual s c D) D ↔ Real.pi/3 ≤ α) ∧
    (α<Real.pi/3 → ∀ M, D*(3*r)<M → ∃ ell, ScaledActual s c D ell ∧ ell<M) := by
  dsimp only
  let s := Real.sin (α/2)
  let c := Real.cos (α/2)
  let r := s/(1+s)
  have H := bellman_real_normalized_threshold α ha hA cover
  change (InfimumOf (ScaledActual s c D) D ↔ _) ∧ _
  constructor
  · rw [scaledActualInfimumIff]
    have scale := scale_infimum_budget (s := s) (c := c) (b := 1) hD
    rw [mul_one] at scale
    rw [scale, ← actualInfimumIff]
    exact H.1
  · intro hα M hM
    have hh : 3*r < M/D := (lt_div_iff₀ hD).2 (by nlinarith)
    obtain ⟨a,ha,haM⟩ := H.2 hα _ hh
    have hscale : D*a/D=a := by field_simp
    have hl : ScaledBudget s c D (D*a) := by
      apply (scaledBudget_iff hD).2
      rw [hscale]
      exact actualIntoBudget ha
    obtain ⟨b,hb,hactual⟩ := scaledBudgetYieldsActual hl
    exact ⟨b,hactual,hb.trans_lt (by nlinarith [(lt_div_iff₀ hD).1 haM])⟩

#print axioms bellman_real_threshold

end OSP.BellmanRhombus
