import GreenArc
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

namespace OSP.Green69
open Finset
open scoped BigOperators
noncomputable section

abbrev Plane := ℝ×ℝ

def Between (p z q : Plane) : Prop :=
  ∃ t : ℝ, 0<t ∧ t<1 ∧ z.1=(1-t)*p.1+t*q.1 ∧ z.2=(1-t)*p.2+t*q.2

def Collinear3 (p q z : Plane) : Prop :=
  (q.1-p.1)*(z.2-p.2)=(q.2-p.2)*(z.1-p.1)

def HasLine (A : Finset Plane) (k : ℕ) : Prop :=
  ∃ p∈A, ∃ q∈A, p≠q ∧ ∃ T : Finset Plane,
    T⊆A ∧ k≤T.card ∧ ∀ z∈T, Collinear3 p q z

def VisibleClique (A : Finset Plane) (l : ℕ) : Prop :=
  ∃ T : Finset Plane, T⊆A ∧ T.card=l ∧
    ∀ p∈T, ∀ q∈T, p≠q → ¬ ∃ z∈A, Between p z q

noncomputable def TriplePairs (A : Finset Plane) : Finset (Plane×Plane) := by
  classical
  exact (A ×ˢ A).filter (fun (p,q) => p≠q ∧
    ∃ z∈A, z≠p ∧ z≠q ∧ Collinear3 p q z)

def onCubic (F : MvPolynomial (Fin 2) ℝ) (p : Plane) : Prop :=
  MvPolynomial.eval (fun i => if i=0 then p.1 else p.2) F = 0

def Green69 : Prop :=
  ∀ k ≥ 2, ∀ δ : ℝ, 0<δ → ∃ c : ℝ, 0<c ∧ ∃ N : ℕ,
    ∀ A : Finset Plane, N≤A.card → ¬HasLine A k →
      δ*(A.card : ℝ)^2 ≤ ((TriplePairs A).card:ℝ) →
      ∃ (F : MvPolynomial (Fin 2) ℝ) (T : Finset Plane),
        F≠0 ∧ F.totalDegree≤3 ∧ T⊆A ∧ c*(A.card:ℝ) ≤ (T.card:ℝ) ∧
        ∀ p∈T, onCubic F p

def BigLineBigClique : Prop :=
  ∀ k ≥ 2, ∀ l ≥ 2, ∃ N : ℕ,
    ∀ A : Finset Plane, N≤A.card → HasLine A k ∨ VisibleClique A l

theorem between_symm {p z q : Plane} (h : Between p z q) : Between q z p := by
  obtain ⟨t,h0,h1,hx,hy⟩ := h
  exact ⟨1-t,by linarith,by linarith,by rw [hx]; ring,by rw [hy]; ring⟩

theorem triple_of_between {p z q : Plane} (hp : p≠q) (h : Between p z q) :
    z≠p ∧ z≠q ∧ Collinear3 p q z := by
  obtain ⟨t,h0,h1,hx,hy⟩ := h
  have main (hn : z=p) : False := by
    apply hp
    apply Prod.ext
    · have h := congrArg Prod.fst hn
      have hh : t*(p.1-q.1)=0 := by nlinarith only [h,hx]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h0.ne')
    · have h := congrArg Prod.snd hn
      have hh : t*(p.2-q.2)=0 := by nlinarith only [h,hy]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h0.ne')
  have main' (hn : z=q) : False := by
    apply hp
    apply Prod.ext
    · have h := congrArg Prod.fst hn
      have hh : (1-t)*(p.1-q.1)=0 := by nlinarith only [h,hx]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_pos.mpr h1).ne')
    · have h := congrArg Prod.snd hn
      have hh : (1-t)*(p.2-q.2)=0 := by nlinarith only [h,hy]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_pos.mpr h1).ne')
  exact ⟨main,main',by unfold Collinear3; rw [hx,hy]; ring⟩

def ArcChart (A : Finset Plane) (m : ℕ) : Prop :=
  ∃ (x : ℕ→ℝ) (f : ℝ→ℝ) (I : Set ℝ) (T : Plane→Plane),
    StrictMono x ∧ (∀ i<m,x i∈I) ∧
    (∀ a∈I, ∀ b∈I, ∀ u, a<u → u<b → u∈I) ∧
    ChordConvex f I ∧
    (∀ a∈I, ∀ b∈I, ∀ u∈I, a<u → u<b →
      (b-a)*f u < (b-u)*f a+(u-a)*f b) ∧
    Function.Injective T ∧
    (∀ p z q, Between p z q → Between (T p) (T z) (T q)) ∧
    (∀ i<m, (x i,f (x i)) ∈ A.image T)

theorem power_bracket (n : ℕ) (hn : 0<n) :
    ∃ h : ℕ, 2^h≤n ∧ n<2^(h+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h0 : n=0
      · subst n
        exact ⟨0,by decide,by decide⟩
      obtain ⟨h,hlo,hhi⟩ := ih (by omega)
      by_cases hc : n+1<2^(h+1)
      · exact ⟨h,by omega,hc⟩
      · have he : n+1=2^(h+1) := by omega
        refine ⟨h+1,by omega,?_⟩
        rw [pow_succ,← he]
        omega

theorem chord_of_between {x y u v : ℝ} {f : ℝ→ℝ} (hxy : x<y)
    (ht : Between (x,f x) (u,v) (y,f y)) : OnOpenChord f u v x y := by
  obtain ⟨t,h0,h1,hu,hv⟩ := ht
  change u=(1-t)*x+t*y at hu
  change v=(1-t)*f x+t*f y at hv
  refine ⟨?_,?_,?_⟩
  · have h := mul_pos h0 (sub_pos.mpr hxy)
    nlinarith only [hu,h]
  · have h := mul_pos (sub_pos.mpr h1) (sub_pos.mpr hxy)
    nlinarith only [hu,h]
  · rw [hu,hv]
    ring

theorem visible_from_chart (hT : TuranNonedges) (A : Finset Plane) (m h a q : ℕ)
    (hArc : ArcChart A m) (hm : 2^h≤m) (hq : 0<q) (ha : 2*q≤2^a)
    (C : ℝ) (hCA : (A.card:ℝ)≤C*2^h)
    (hh : 8*(q:ℝ)*C < ((h+1-a : ℕ):ℝ)) :
    VisibleClique A (q+1) := by
  classical
  obtain ⟨x,f,I,T,hx,hxi,hinterval,hconv,hstrict,hTinj,hTbt,hmap⟩ := hArc
  let B := A.image T
  have hB : (B.card:ℝ) ≤ C*2^h := by
    simpa [B,card_image_of_injective A hTinj] using hCA
  obtain ⟨s,hsub,hcard,hvis⟩ := visible_clique_if_few_blockers hT h a q hq ha f I
    hinterval hconv hstrict x hx (fun i hi => hxi i (hi.trans_le hm)) B C hB hh
  have extr (i : ℕ) (hi : i∈s) : ∃ p∈A, T p=(x i,f (x i)) :=
    mem_image.mp (hmap i ((mem_range.mp (hsub hi)).trans_le hm))
  choose pt hpt htxy using extr
  let toPoint (i : (↑s : Type)) : Plane := pt i.1 i.2
  have hptinj : Function.Injective toPoint := by
    intro i j hij
    apply Subtype.ext
    apply hx.injective
    exact congrArg Prod.fst ((htxy i i.2).symm.trans ((congrArg T hij).trans (htxy j j.2)))
  refine ⟨s.attach.image toPoint, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact hpt i i.2
  · rw [card_image_of_injective s.attach hptinj,card_attach,hcard]
  · intro p hp r hr hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    rintro ⟨z,hz,hzbt⟩
    have H := hTbt _ _ _ hzbt
    change Between (T (pt i i.2)) (T z) (T (pt j j.2)) at H
    rw [htxy i i.2,htxy j j.2] at H
    have hzn : T z∈B := mem_image_of_mem _ hz
    rcases lt_trichotomy i.1 j.1 with hij|hij|hij
    · exact hvis i i.2 j j.2 hij ⟨T z,hzn,chord_of_between (hx hij) H⟩
    · exact hne (congrArg toPoint (Subtype.ext hij))
    · exact hvis j j.2 i i.2 hij ⟨T z,hzn,chord_of_between (hx hij) (between_symm H)⟩

#print axioms visible_from_chart
#print axioms triple_of_between
end
end OSP.Green69
