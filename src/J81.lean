import J80

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}


namespace Twin
variable (T : S.Twin z i j l b) (M : S.Board v i j h k)
include T

include M

theorem first_open (ha : 1 ≤ r) (hb : r ≤ b) (hf : S.freeLine i j 1 r h)
    (hn : ¬ S.edgeAt i j 1 r h 0) : S.unitAt i j 1 r h k := by
  obtain ⟨x,hx,hh,hk⟩ := T.first_pair M (r:=r) (by omega) (by omega)
  obtain ⟨w,a,N,he,hn'⟩ := M.side_next
  obtain ⟨y,hy,hh',hy'⟩ := T.first_pair N (r:=r) (by omega) (by omega)
  have eq : x=y := by by_contra he;exact hn ⟨x,hx,y,hy,he,hh,hh'⟩
  subst y
  have hc := M.inward N he hf hx hh hk hy'
  obtain ⟨u,c,O,hc',ho⟩ := M.swap.side_next
  obtain ⟨d,hd,hd₁,hd₂⟩ := T.first_pair O (r:=r) (by omega) (by omega)
  have hh₁ := (S.sl_iff _).mp hd.1 h
  by_cases hn₁ : 1 ≤ S.sl h d
  · exact M.release hx hd hh hk hn₁ hd₁
  have eq : x=d := M.eq (hx.2.1.trans hd.2.1.symm) (hx.2.2.trans hd.2.2.symm)
    (by omega) (hk.trans hd₁.symm)
  subst d
  obtain ⟨q,hq⟩ := Walls.common S (one_site.mp (S.unit_site v i))
  have common (l : I) (hl : S.sl l (S.firstSite v i)=0) : S.level l q=0 := by
    apply (S.level_zero _ _).mpr;apply hq
    change (Walls.bank S l).r (embed (S.firstSite v i))=0
    rw [Row.at_int,Walls.bank_int];unfold sl at hl; exact_mod_cast hl
  have H : S.Board q j h k a := ⟨common j (S.first_kept M.j0 M.ij.symm),
    common h (S.first_kept M.h0 M.ih.symm),common k (S.first_kept M.k0 M.ik.symm),
    common a (T.follows M ha hb hx hh hk hy'),M.jh,M.jk,N.jk,M.hk,N.hk,
    by rintro rfl; have := M.k0;omega⟩
  have hl := H.all_rows (common c (T.follows M ha hb hx hh hk hd₂))
  rcases hl with h'|h'|h'|h'
  · exact (O.jk h'.symm).elim
  · subst c;have := M.h0;omega
  · exact (O.hk h'.symm).elim
  subst c;omega

end Twin

end Oda.Concrete.Smooth

