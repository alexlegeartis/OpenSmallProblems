import GreenCells
import Mathlib.Data.Finset.Sort

namespace OSP.Green69
open Finset
noncomputable section

def IntervalInOrder (I : Set ℝ) : Prop :=
  ∀ a∈I, ∀ b∈I, ∀ u, a<u → u<b → u∈I

def StrictChord (f : ℝ→ℝ) (I : Set ℝ) : Prop :=
  ∀ a∈I, ∀ b∈I, ∀ u∈I, a<u → u<b →
    (b-a)*f u < (b-u)*f a+(u-a)*f b

theorem weak_chord_of_strict {f I} (h : StrictChord f I) : ChordConvex f I :=
  fun x hx y hy z hz hxy hyz => (h x hx z hz y hy hxy hyz).le

theorem arc_chart_zero (A : Finset Plane) : ArcChart A 0 := by
  classical
  refine ⟨fun i => (i:ℝ),fun _ => 0,∅,id,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j hh; change (i:ℝ)<(j:ℝ); exact_mod_cast hh
  · simp
  · simp [Set.mem_empty_iff_false]
  · simp [ChordConvex, Set.mem_empty_iff_false]
  · simp [Set.mem_empty_iff_false]
  · exact fun _ _ h => h
  · exact fun _ _ _ h => h
  · simp

theorem extension_of_finite_strict {m : ℕ} (hm : 0<m) (z : Fin m→ℝ) (hz : StrictMono z) :
    ∃ x : ℕ→ℝ, StrictMono x ∧ ∀ (i : ℕ) (hi : i<m), x i=z ⟨i,hi⟩ := by
  classical
  let L : Fin m := ⟨m-1,by omega⟩
  let x (i : ℕ) : ℝ := if hi : i<m then z ⟨i,hi⟩ else z L+(i:ℝ)-(m:ℝ)+1
  refine ⟨x,?_ ,fun i hi => by simp [x,hi]⟩
  intro i j hij
  by_cases hj : j<m
  · have hi := hij.trans hj
    simpa [x,hi,hj] using hz (show (⟨i,hi⟩:Fin m)<⟨j,hj⟩ from hij)
  · by_cases hi : i<m
    · have hL : (⟨i,hi⟩:Fin m)≤L := by change i≤m-1; omega
      have hh := hz.monotone hL
      have hj' : (m:ℝ)≤j := by exact_mod_cast (not_lt.mp hj)
      simp [x,hi,hj]
      linarith
    · have hhj : (i:ℝ)<j := by exact_mod_cast hij
      simp [x,hi,hj]
      linarith

def GraphPatch (P : Finset Plane) : Prop :=
  ∃ (f : ℝ→ℝ) (I : Set ℝ),
    IntervalInOrder I ∧ (StrictChord f I ∨ StrictChord (fun x => -f x) I) ∧
    ∀ p∈P,p.1∈I ∧ p.2=f p.1

theorem graph_patch_chart (A P : Finset Plane) (hPA : P⊆A) (hP : GraphPatch P) :
    ArcChart A P.card := by
  classical
  rcases P.eq_empty_or_nonempty with rfl|hne
  · simpa using arc_chart_zero A
  obtain ⟨f,I,hI,hf,hP⟩ := hP
  let xs := P.image Prod.fst
  have hinj : Set.InjOn Prod.fst (↑P : Set Plane) := by
    intro p hp q hq h
    exact Prod.ext h ((hP p hp).2.trans ((congrArg f h).trans (hP q hq).2.symm))
  let m := P.card
  have hc : xs.card=m := card_image_of_injOn hinj
  have hm : 0<m := card_pos.mpr hne
  let z : Fin m ↪o ℝ := xs.orderEmbOfFin hc
  obtain ⟨x,hx,he⟩ := extension_of_finite_strict hm z z.strictMono
  have coord (i : ℕ) (hi : i<m) :
      ∃ p∈P,p.1=x i ∧ p.2=f (x i) := by
    have H : x i ∈ xs := by rw [he i hi]; exact xs.orderEmbOfFin_mem hc _
    obtain ⟨p,hp,h⟩ := mem_image.mp H
    exact ⟨p,hp,h,(hP p hp).2.trans (congrArg f h)⟩
  have hxi (i:ℕ) (hi:i<m) : x i∈I := by
    obtain ⟨p,hp,h,_⟩ := coord i hi
    rw [← h]
    exact (hP p hp).1
  rcases hf with hs|hs
  · refine ⟨x,f,I,id,hx,hxi,hI,weak_chord_of_strict hs,hs,
      fun _ _ h => h,fun _ _ _ H => H,?_⟩
    intro i hi
    obtain ⟨p,hp,hx',hy⟩ := coord i hi
    exact mem_image.mpr ⟨p,hPA hp,Prod.ext hx' hy⟩
  · let T (p:Plane) : Plane := (p.1,-p.2)
    have hTinj : Function.Injective T := by
      intro p q hh
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change p.1=q.1 at h1
      change -p.2 = -q.2 at h2
      exact Prod.ext h1 (neg_injective h2)
    have hT (p q r : Plane) (hh : Between p q r) : Between (T p) (T q) (T r) := by
      obtain ⟨t,h0,h1,hx',hy'⟩ := hh
      refine ⟨t,h0,h1,hx',?_⟩
      change -q.2 = (1-t)*(-p.2)+t*(-r.2)
      rw [hy']
      ring
    refine ⟨x,fun u => -f u,I,T,hx,hxi,hI,weak_chord_of_strict hs,hs,hTinj,hT,?_⟩
    intro i hi
    obtain ⟨p,hp,hx',hy⟩ := coord i hi
    exact mem_image.mpr ⟨p,hPA hp,Prod.ext hx' (congrArg Neg.neg hy)⟩

#print axioms graph_patch_chart
end
end OSP.Green69
