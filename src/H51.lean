import H50

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem band {M : (B.pad h).Tip (bank S)} (L : Walk M (-1)) {k : I}
    (hk : (bank S k).r (L.route.atT (1/2)) = 0)
    (hd : (bank S k).n M.d = 1) (he : (bank S k).n M.e = 1)
    (hs : (bank S k).s M.x = 1) (hc : L.cost = 2) :
    Kind M 1 1 L.route.j ∧
    ∀ v : V, S.row L.route.j v = S.height L.route.j →
      2 ≤ S.level W.a v + S.level U.a v ∧ S.level W.a v + S.level U.a v ≤ 3 := by
  rcases L.shape with ⟨_,h₀⟩|⟨hg,hg'⟩
  · omega
  refine ⟨hg,?_⟩
  have h₁ := equality_case L.base.route (k:=L.route.j) (α:=1) (β:=1) (t:=0)
    (by simpa [Track.atT] using root M) (by simp [Track.real_at,hg.1])
    (by
      intro d hd
      rw [slope M (k:=L.route.j) hd,slope M (k:=L.base.route.i) hd,
        slope M (k:=L.base.route.j) hd,hg.2.1,hg.2.2,L.base.left.2.1,L.base.left.2.2,
        L.base.right.2.1,L.base.right.2.2];ring)
    (by rw [hg',hc])
  have h₂ := equality_case L.route (k:=k) (α:=0) (β:=1) L.endpt hk
    (by
      intro d ht
      rw [slope M (k:=k) ht,slope M (k:=L.route.j) ht,hd,he,hg.2.1,hg.2.2,one_mul,
        zero_mul,zero_add])
    (by
      rw [Track.real_at,hs,Int.cast_one] at hk
      exact_mod_cast (show ((bank S k).n L.route.m:ℝ) = -2 by linarith))
  intro v hv
  have hvm := (W.deck_site U h B.x _).mp M.hx.1
  have hfi := h₁ (v-M.x)
  have hse := h₂ (v-M.x)
  have val (i : I) : (bank S i).n (v-M.x) = (bank S i).s v - (bank S i).s M.x := by
    rw [map_sub,Row.s,Row.s];ring
  have hw : W.p (v-M.x) = 1 - S.level W.a v := by
    rw [map_sub,hvm.1,B.first,level];change W.p v - _ = 1 - (S.height W.a - W.p v);ring
  have hu : U.p (v-M.x) = 1 - S.level U.a v := by
    rw [map_sub,hvm.2,B.second,level];change U.p v - _ = 1 - (S.height U.a - U.p v);ring
  have hv' : (bank S L.route.j).s v = 0 := by rw [bank_int,hv,sub_self]
  simp only [hw,hu,val,hs,hg.1,hv',L.base.route.hi,L.base.route.hj,zero_mul,one_mul] at hfi hse
  have nn (i : I) : 0 ≤ (bank S i).s v := by rw [bank_int];exact sub_nonneg.mpr (S.on_vertex i v)
  have := nn L.base.route.i;have := nn L.base.route.j;have := nn k;omega

end Over

end Oda.Concrete.Smooth.Walls

