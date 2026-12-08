import ThrackleRegularPayment

namespace OSP.Thrackle
namespace Ribbon
open scoped BigOperators Classical
variable {V E F T : Type*} [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq F] [DecidableEq T]
  {G : PlaneGraph V E} {R : Ribbon G F}

theorem longCount_strict_of_short_corner [Fintype F] (s : R.Side)
    (hs : R.len s.1 < 12) (hD : 0 < G.degree (R.vertex s.1 s.2)) :
    R.longCount (R.vertex s.1 s.2) < G.degree (R.vertex s.1 s.2) := by
  classical
  let v := R.vertex s.1 s.2
  letI : NeZero (G.degree v) := ⟨hD.ne'⟩
  letI (f : F) : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  letI : Fintype (R.LongAt v) := Fintype.ofFinite _
  letI : Fintype {t : R.Side // R.vertex t.1 t.2 = v} := Fintype.ofFinite _
  have hnon : ¬ Function.Surjective (R.longAtEmbed v) := by
    intro h
    obtain ⟨t,he⟩ := h ⟨s,rfl⟩
    have hf : t.1.val = s.1 := congrArg (fun t : {s : R.Side // R.vertex s.1 s.2 = v} => t.val.1) he
    exact (not_le_of_gt hs) (hf ▸ t.1.property)
  have hcard := Fintype.card_lt_of_injective_not_surjective _ (R.longAtEmbed v).injective hnon
  rw [Fintype.card_congr (R.allCornersEquiv v),ZMod.card,←Nat.card_eq_fintype_card,R.longCount_as_card] at hcard
  exact hcard

namespace ChartSystem
variable (P : R.ChartSystem T)

theorem full_vertex_payment [Fintype T] [Fintype F] [Fintype V] [Fintype R.LongFace]
    (hmin : ∀ v, 2 ≤ G.degree v) (hE : ∀ t, Function.Injective (R.edge (P.1 t)))
    (hNoOctDec : ∀ q : R.Side, R.IsDecagon q.1 → ¬R.IsOctagon (R.opposite q))
    (hOct : ∀ f, R.IsOctagon f → Function.Injective (R.vertex f))
    (hsep : R.OctagonsSeparated) :
    (3/2 : ℚ) * (((Finset.univ : Finset (Dart T)).filter P.Mode2).card : ℚ) ≤
      6 * (∑ v, vertexSlack G.degree R.longCornerTable v) := by
  classical
  let E₂ := (Finset.univ : Finset (Dart T)).filter P.Mode2
  let M := E₂.product (Finset.univ : Finset (Fin 2))
  let locate (a : Dart T × Fin 2) := P.endVertex a.1 a.2
  let b (v : V) := (M.filter (fun a => locate a = v)).card
  have sum_b : (∑ v, b v) = 2 * E₂.card := by
    have h := Finset.sum_fiberwise M locate (fun _ => (1 : ℕ))
    simpa [b,M,Finset.card_product,Nat.mul_comm] using h
  have hsmall (v : V) : b v ≤ 2 := by
    have hh := P.any_vertex_at_most_two_regular_gap_ends hOct hsep v
    apply le_trans (Finset.card_le_card ?_) hh
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2⟩
  have hsingle (v : V) : (3/4 : ℚ) * b v ≤ 6 * vertexSlack G.degree R.longCornerTable v := by
    by_cases hz : b v = 0
    · rw [hz]
      have hr := vertexSlack_nonneg G.degree R.longCornerTable (fun q => by
        rw [← R.longCount_eq_longCorners]
        exact R.longCount_le_degree q (by have := hmin q; omega)) v
      linarith
    · have hh : (M.filter (fun a => locate a = v)).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
      obtain ⟨⟨s,i⟩,hs⟩ := hh
      have hv : P.endVertex s i = v := (Finset.mem_filter.mp hs).2
      have hExc : P.Exceptional s :=
        ((Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hs).1).1).2).2
      have h4 : 4 ≤ G.degree v := hv ▸ P.exceptional_ends_high hmin hE hNoOctDec s hExc i
      obtain ⟨k,hk⟩ := P.end_contains_label_vertex s i
      have hC : R.vertex (P.endLabel s i) k = v := hk.trans hv
      have hL : R.len (P.endLabel s i) < 12 := by have := P.end_on_label_oct s i; unfold Ribbon.IsOctagon at this; omega
      have hLT : R.longCount v < G.degree v := by
        have h := R.longCount_strict_of_short_corner ⟨P.endLabel s i,k⟩ hL (hC.symm ▸ (by omega : 0 < G.degree v))
        exact hC ▸ h
      have hquart := marked_vertex_quarter (G.degree v) (R.longCount v) h4 (by omega)
      have hvs : 1/4 ≤ vertexSlack G.degree R.longCornerTable v := by
        rw [vertexSlack,if_pos h4,←R.longCount_eq_longCorners]
        exact hquart
      have hb : (b v : ℚ) ≤ 2 := by exact_mod_cast hsmall v
      linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hsingle v)
  rw [← Finset.mul_sum,← Finset.mul_sum,← Nat.cast_sum,sum_b] at hsum
  push_cast at hsum
  dsimp [E₂] at hsum ⊢
  linarith

#print axioms full_vertex_payment
end ChartSystem
end Ribbon
end OSP.Thrackle
