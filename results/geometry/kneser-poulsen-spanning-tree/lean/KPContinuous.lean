import KPAffine
open scoped BigOperators
namespace OSP.KPWitness
noncomputable section

abbrev Param := ℝ × (Fin 5 → ℝ)
def Times : Set ℝ := Set.Icc (1/4:ℝ) (3/4)
def TimeStrip : Set Param := Prod.fst ⁻¹' Times
def ParamDomain (b : Bool) : Set Param :=
  {r | r.1 ∈ Times ∧ r.2 ∈ Domain b r.1}

theorem cont_rhs (b : Bool) (k : Fin 2) : Continuous (fun t => coneRhs b t k) := by
  unfold coneRhs
  fun_prop

theorem cont_offset (b : Bool) (i : Fin 9) : Continuous (fun t => offset b t i) := by
  unfold offset normZ
  fun_prop

theorem cont_opaque (i : Fin 9) : Continuous (fun r : Param => opaqueBits r.2 i) := by
  have h (j : Fin 5) : Continuous (fun r : Param => r.2 j) :=
    (continuous_apply j).comp continuous_snd
  fin_cases i <;> first | exact h _ | exact continuous_const

theorem cont_sumOpaque (k : Fin 2) :
    Continuous (fun r : Param => sumG (opaqueBits r.2) k) := by
  unfold sumG
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (cont_opaque i))

theorem cont_fill (b : Bool) (i : Fin 9) : Continuous (fun r : Param => fill b r.1 r.2 i) := by
  unfold fill
  apply Continuous.add (Continuous.add (cont_opaque i) _) _
  · split
    · exact ((cont_rhs b 0).comp continuous_fst).sub (cont_sumOpaque 0)
    · exact continuous_const
  · split
    · exact ((cont_rhs b 1).comp continuous_fst).sub (cont_sumOpaque 1)
    · exact continuous_const

theorem cont_fill_recov (b : Bool) (k : Fin 7) :
    Continuous (fun r : Param => recov (fun i => -eps b * fill b r.1 r.2 i - offset b r.1 i) k) := by
  unfold recov
  refine continuous_finset_sum _ (fun j _ => continuous_const.mul ?_)
  exact (continuous_const.mul (cont_fill b (sel j))).sub
    ((cont_offset b (sel j)).comp continuous_fst)

theorem continuousOn_chartE (b : Bool) :
    ContinuousOn (fun r : Param => chartE b r.1 r.2) TimeStrip := by
  apply (PiLp.continuous_toLp 2 (fun _ : I6 => ℝ)).comp_continuousOn
  apply continuousOn_pi.mpr
  intro i
  cases i with
  | inl j =>
    change ContinuousOn (fun r : Param =>
      recov (fun i => -eps b * fill b r.1 r.2 i - offset b r.1 i) ⟨j.val+1,by omega⟩ /
        (2 * Real.sqrt (1-r.1))) TimeStrip
    apply (cont_fill_recov b _).continuousOn.div
    · fun_prop
    · intro r hr
      have h : r.1 ≤ 3/4 := hr.2
      have hh : 0 < 1-r.1 := by linarith
      positivity
  | inr j =>
    change ContinuousOn (fun r : Param =>
      recov (fun i => -eps b * fill b r.1 r.2 i - offset b r.1 i) ⟨j.val+4,by omega⟩ /
        (2 * Real.sqrt r.1)) TimeStrip
    apply (cont_fill_recov b _).continuousOn.div
    · fun_prop
    · intro r hr
      have h : (1:ℝ)/4 ≤ r.1 := hr.1
      positivity

theorem continuous_Z (i : Fin 9) : Continuous (fun t => Z t i) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I6 => ℝ)).comp
  apply continuous_pi
  intro j
  cases j
  · change Continuous (fun t : ℝ => Real.sqrt (1-t) * (p i _ : ℝ))
    fun_prop
  · change Continuous (fun t : ℝ => Real.sqrt t * (q i _ : ℝ))
    fun_prop

theorem domain_closed (b : Bool) : IsClosed (ParamDomain b) := by
  have he : ParamDomain b =
      TimeStrip ∩ (⋂ j : Fin 5, {r : Param | 0 ≤ r.2 j}) ∩
        (⋂ k : Fin 2, {r : Param | sumG (opaqueBits r.2) k ≤ coneRhs b r.1 k}) := by
    ext r
    simp [ParamDomain, TimeStrip, Domain, and_assoc]
  rw [he]
  exact ((isClosed_Icc.preimage continuous_fst).inter (isClosed_iInter fun j =>
    isClosed_le continuous_const ((continuous_apply j).comp continuous_snd))).inter
      (isClosed_iInter fun k => isClosed_le (cont_sumOpaque k) ((cont_rhs b k).comp continuous_fst))

def AmbientBox : Set Param := Times ×ˢ (Set.Icc 0 (fun _ => 70))
def MiddleBox : Set Param := (Set.Icc (3/8:ℝ) (5/8)) ×ˢ (Set.Icc 0 (fun _ => 1/100))

theorem domain_subset_box (b : Bool) : ParamDomain b ⊆ AmbientBox := by
  intro r hr
  exact ⟨hr.1, fun j => (domain_in_box b r.1 hr.1 hr.2 j).1,
    fun j => (domain_in_box b r.1 hr.1 hr.2 j).2⟩

theorem box_subset_domain (b : Bool) : MiddleBox ⊆ ParamDomain b := by
  intro r hr
  refine ⟨⟨?_, ?_⟩, box_in_domain_middle b r.1 hr.1 (fun j => ⟨hr.2.1 j, hr.2.2 j⟩)⟩
  · have hh := hr.1.1
    linarith
  · have hh := hr.1.2
    linarith

theorem domain_compact (b : Bool) : IsCompact (ParamDomain b) :=
  (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (domain_closed b) (domain_subset_box b)

#print axioms continuousOn_chartE
#print axioms domain_compact
end
end OSP.KPWitness
