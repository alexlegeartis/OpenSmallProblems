import BorsukSevenThinRectExclude
import BorsukSevenContactNormal
open scoped BigOperators RealInnerProductSpace
open OSP.Borsuk.ThickCertificate (rowRLo rowRHi rowU rowH)
namespace OSP.Borsuk.ThinCertificate
set_option maxHeartbeats 1000000

theorem thin_span_normal {p : Fin 7 → E7} {n : E7} {w : Fin 7 → ℝ}
    (ha : AffineIndependent ℝ p) (hw : ∑ j,w j=1) (hc : ∑ j,w j • p j=0)
    (hn : n≠0) (hp : ∀ j,⟪n,p j⟫=0) :
    Submodule.span ℝ (Set.range p)=(ℝ ∙ n)ᗮ := by
  have hd : Module.finrank ℝ (Submodule.span ℝ (Set.range p))=6 := by
    rw [seven_contact_span_eq hw hc]
    exact ha.finrank_vectorSpan (by decide)
  have ht := (ℝ ∙ n : Submodule ℝ E7).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hn,show Module.finrank ℝ E7=7 by simp [E7]] at ht
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (by
      rintro _ ⟨j,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hp j))
  · omega

theorem seven_thin_rect_exclude_euclidean (b : Fin 14)
    {r h R t v S B u : ℝ} {p : Fin 7 → E7} {w : Fin 7 → ℝ} {x n : E7}
    (hrL : (rowRLo b:ℝ)≤r) (hrH : r≤rowRHi b)
    (hR : 0<R) (h0 : 0≤h) (hH : h≤rowH b) (hRs : R^2+h^2=r^2)
    (ht : -(rowJ b:ℝ)≤t) (ht' : t≤rowC b)
    (hv0 : 0≤v) (hv1 : v≤rowU b) (hS0 : 0<S)
    (hS : 405/1000-v^2≤S^2) (hB0 : 0≤B) (hB : B^2=r^2-(1/(2*r)-r)^2)
    (hu0 : u≤(17/200)*B+1/(200000*S))
    (hw : ∀ a,0<w a) (hW : ∑ a,w a=1) (hcent : ∑ a,w a • p a=0)
    (hmax : ∀ a,w a≤w 0)
    (hA : AffineIndependent ℝ p) (hn : n≠0) (hpN : ∀ a,⟪n,p a⟫=0) (hxN : ⟪n,x⟫=0)
    (hp : ∀ a,‖p a‖^2=R^2) (hDist : ∀ a b,‖p a-p b‖^2≤1)
    (hxP : ⟪x,p 0⟫=0) (hEnergy : ‖x‖^2=1-t^2) :
    let e := h/(2*r*R)
    let u' := max 0 (u+e*t)
    let k' := v/(2*r*S)-e*t
    0≤k' →
    (∀ j : Fin 6,-u'-k'*(1-‖p 0-p j.succ‖^2)≤⟪x,p j.succ⟫) →
    False := by
  dsimp only
  intro hk hslack
  let e := h/(2*r*R)
  let u' := max 0 (u+e*t)
  let k' := v/(2*r*S)-e*t
  let D (j : Fin 6) := k'*(1-‖p 0-p j.succ‖^2)
  let sl (j : Fin 6) := ⟪x,p j.succ⟫+u'+D j
  have hd (j : Fin 6) : 0≤D j := mul_nonneg hk (sub_nonneg.mpr (hDist 0 _))
  have hs (j : Fin 6) : 0≤sl j := by dsimp [sl,D,u',k',e]; linarith only [hslack j]
  have hcn (z : E7) : energy z.ofLp=‖z‖^2 := by rw [EuclideanSpace.real_norm_sq_eq]; rfl
  have hcd (z y : E7) : sqDistance z.ofLp y.ofLp=‖z-y‖^2 := by
    simp [sqDistance,EuclideanSpace.real_norm_sq_eq,PiLp.sub_apply]
  have hid (z y : E7) : coordinatesDot z.ofLp y.ofLp=⟪z,y⟫ := by
    simp [PiLp.inner_apply,coordinatesDot,RCLike.inner_apply,conj_trivial,mul_comm]
  have hwc (j : Fin 7) : ∑ i,w i*(p i).ofLp j=0 := by
    have H := congrArg (fun z : E7=>z.ofLp j) hcent
    simpa [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] using H
  have hmem : x∈Submodule.span ℝ (Set.range p) := by
    rw [thin_span_normal hA hW hcent hn hpN]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hxN
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
  have hcx : x.ofLp=fun z=>∑ a,c a*(p a).ofLp z := by
    funext j
    have H := congrArg (fun z : E7=>z.ofLp j) hc
    simpa [WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_eq_mul] using H.symm
  have hwrows := seven_contact_weight_rows (p:=fun a=>(p a).ofLp) hW hwc (fun a=>by rw [hcn,hp])
  have hdSum : ∑ j,w j.succ*D j=k'*(1-2*R^2-w 0) := by
    have hw0 := hwrows 0
    rw [Fin.sum_univ_succ] at hw0
    have hw0' : w 0+(∑ j : Fin 6,w j.succ*(1-‖p 0-p j.succ‖^2))=1-2*R^2 := by
      simpa [Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero _),mul_comm,hcd] using hw0
    calc
      _=∑ j : Fin 6,k'*(w j.succ*(1-‖p 0-p j.succ‖^2)) := by
        exact Finset.sum_congr rfl (fun j _=>by dsimp [D]; ring)
      _=k'*(1-2*R^2-w 0) := by
        rw [← Finset.mul_sum]
        congr 1
        linarith only [hw0']
  have hxs : ∑ j : Fin 6,w j.succ*⟪x,p j.succ⟫=0 := by
    have H := congrArg (fun z : E7=>⟪x,z⟫) hcent
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at H
    rw [Fin.sum_univ_succ,hxP,mul_zero,zero_add] at H
    exact H
  have hwS : ∑ j : Fin 6,w j.succ=1-w 0 := by
    rw [Fin.sum_univ_succ] at hW
    linarith only [hW]
  have hsSum : ∑ j,w j.succ*sl j=(1-w 0)*u'+k'*(1-2*R^2-w 0) := by
    simp only [sl,mul_add,Finset.sum_add_distrib,hxs,zero_add,←Finset.sum_mul,hwS,hdSum]
  have hprof : ∀ a,coordinatesDot x.ofLp (p a).ofLp=Fin.cases 0 (fun j=>-u'+sl j-D j) a := by
    intro a
    rw [hid]
    refine Fin.cases ?_ (fun j=>?_) a
    · exact hxP
    · simp only [Fin.cases_succ,sl]
      ring
  exact seven_thin_rect_exclude b hrL hrH hR h0 hH hRs ht ht' hv0 hv1 hS0 hS hB0 hB hu0 hw hW
    hwc (fun a=>by rw [hcn,hp]) (fun a b=>by rw [hcd]; exact hDist a b) hmax hs hd hcx
    (by rw [hcn,hEnergy]) hk hdSum hsSum hprof

#print axioms thin_span_normal
#print axioms seven_thin_rect_exclude_euclidean
end OSP.Borsuk.ThinCertificate
