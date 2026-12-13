import P51

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

def Shore (S : Smooth V I) (i j h k : I) (v : V) (w : L4) (F : Tone) :=
  S.Roof v i j h k F ∧ S.sl j w=0 ∧ S.sl h w=0 ∧ S.sl k w=0

variable (M : Pit (S.deck i t) H P Q w) (D : Turn (S.deck i t) H P Q w F)
include M D

theorem shore (ht : t=0 ∨ t=1) :
    ∃ v:V, ∃ j h k, Shore S i j h k v w F := by
  obtain ⟨G,ord⟩ := Tests39.order ((S.finite_deck i 0).union (S.finite_deck i t)) F (-asTone H)
  have maxG (x) (hx : x∈S.deck i t) (hne : x≠w) : G x<G w := by
    apply ord x (.inr hx) w (.inr M.base)
    rcases (D.2.1.2 x hx).lt_or_eq with h|h
    · exact .inl h
    exact .inr ⟨h,neg_lt_neg (Int.cast_lt.mpr (D.high M hx h hne))⟩
  obtain ⟨y,hy,hy',_,_⟩ := D.2.2.1
  have hl : S.Loud i G := by
    have he := maxG y hy (by rintro rfl;exact hy'.false)
    refine ⟨w-y,?_,by rw [map_sub];exact (sub_pos.mpr he).ne'⟩
    have h := M.base.2.trans hy.2.symm
    unfold sl at h
    rw [map_sub];omega
  obtain ⟨v,j,h,k,L⟩ := loud_roof hl
  have root : S.Pos i j h k t 0 0 0 := by
    rcases ht with h|h
    · rw [h];exact L.at_corner
    rw [h];exact L.unit
  obtain ⟨x,hx,xi,xj,xh,xk⟩ := root
  have eq : x=w := by
    by_contra hn
    have e := maxG _ ⟨hx,xi⟩ hn
    have b := L.bound M.base
    rw [L.pitch G x,xi,xj,xh,xk] at e
    push_cast at e
    linarith only [b,e]
  subst x
  have non (a:I) (ha : i≠a) : F (S.step v a)≤0 := by
    have hv : v.val∈S.deck i 0 := ⟨one_site.mpr (vertex v),L.i0⟩
    have he : v.val+S.step v a∈S.deck i 0 := ⟨S.unit_site v a,S.first_kept L.i0 ha⟩
    by_contra! hp
    have hg := ord v (.inl hv) _ (.inl he) (.inl (by rw [map_add];linarith only [hp]))
    have hn := L.bound he
    push_cast at hn;linarith only [hn,hg]
  have hj := non _ L.ij
  have hh := non _ L.ih
  have hk := non _ L.ik
  rcases hj.lt_or_eq with hj'|hj'
  · exact ⟨v,j,h,k,⟨L.toBoard,hj',hh,hk⟩,xj,xh,xk⟩
  rcases hh.lt_or_eq with hh'|hh'
  · exact ⟨v,h,k,j,⟨L.toBoard.rotate,hh',hk,hj⟩,xh,xk,xj⟩
  rcases hk.lt_or_eq with hk'|hk'
  · exact ⟨v,k,j,h,⟨L.toBoard.rotate.rotate,hk',hj,hh⟩,xk,xj,xh⟩
  obtain ⟨u,hu,hl⟩ := M.down
  have e : F u=F w := by
    rw [L.pitch F u,L.pitch F w,hu.2,xi,hj',hh',hk'];ring
  exact (hl.not_gt (D.high M hu e (by rintro rfl;exact hl.false))).elim

end Ridge38

end Oda.Concrete.Smooth
