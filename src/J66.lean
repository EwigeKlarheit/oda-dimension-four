import J65

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Planar.Pad
open OdaXII Oda.Assembly
variable {I J : Type*} (P : Pad) (A : I → Row) (B : J → Row)

def longSide (X : Row) :=
  ∃ x y, P.holds A x ∧ P.holds A y ∧ x ≠ y ∧ X.s x=0 ∧ X.s y=0

def chordAt (X : Row) :=
  ∃ x y, P.holds B x ∧ P.holds B y ∧ x ≠ y ∧ X.s x=X.s y ∧ 0 ≤ X.s x

theorem order_ends {X : Row} (hc : P.chordAt B X) {e : L4}
    (he : prime e) (ha : embed e ∈ P.axis) (hz : X.n e = 0)
    (hop : P.critical A B X) :
    ∃ x y t, P.holds B x ∧ P.holds B y ∧ (1:ℝ) ≤ t ∧
      embed (y-x) = t • embed e ∧ 0 ≤ X.s x := by
  obtain ⟨x,y,hx,hy,hn,heq,hp⟩ := hc
  obtain ⟨⟨p,hp',_,hxp⟩,w,hw,hw'⟩ := hop
  have h₁ : extend X.n (p-embed w) ≠ 0 := by
    rw [Row.diff_real,X.at_int,hxp,zero_sub,neg_ne_zero]
    exact_mod_cast hw'.ne
  have h₂ : extend X.n (embed e)=0 := by rw [extend_at,hz,Int.cast_zero]
  have h₃ : embed (y-x) ∈ P.axis := by rw [map_sub];exact P.diff hy.1 hx.1
  have h₄ : extend X.n (embed (y-x))=0 := by rw [extend_at,Row.diff,heq,sub_self,Int.cast_zero]
  obtain ⟨t,h⟩ := P.line (extend X.n) _ _ _ (P.diff hp'.1 hw) ha h₃ h₁ (e_ne he.1) h₂ h₄
  have hne : t ≠ 0 := by
    intro h0;rw [h0,zero_smul] at h
    exact hn.symm (sub_eq_zero.mp (embed_inj (h.trans (map_zero embed).symm)))
  rcases hne.lt_or_gt with ht|ht
  · have hh : embed (x-y) = (-t) • embed e := by rw [← neg_sub y x,map_neg,h,neg_smul]
    exact ⟨y,x,-t,hy,hx,le_of_not_gt (fun h => he.2 _ _ (by linarith) h hh),hh,hp.trans_eq heq⟩
  exact ⟨x,y,t,hx,hy,le_of_not_gt (fun h' => he.2 _ _ ht h' h),h,hp⟩

theorem from_chord {X : Row} (hc : P.chordAt B X) (hop : P.critical A B X) :
    P.reach B X := by
  intro e he ha hz
  obtain ⟨x,y,t,hx,hy,ht,h,hh⟩ := P.order_ends A B hc he ha hz hop
  have ht' : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hs : embed e = t⁻¹ • embed (y-x) := by rw [h,inv_smul_smul₀ ht'.ne']
  have hm := P.edge B hx hy (inv_nonneg.mpr ht'.le) (inv_le_one_of_one_le₀ ht) hs
  refine ⟨embed x,P.real_of_int _ hx,by rw [← map_add]; exact P.real_of_int _ hm,?_⟩
  rw [X.at_int];exact_mod_cast hh

end Oda.Concrete.Planar.Pad

