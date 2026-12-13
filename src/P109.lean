import P108

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Edge35
variable {A : Set L4} {y : L4} {e r s : L4} {β : Bool}

variable (M : Rope (S.deck i t) H P Q w y) (T : S.Triad i H e r s P Q)
include M T

/-- A common smooth base chart, selected by lexicographic exposure
(Q,P,-H). The edge direction in that chart is forced to be a unit. -/
def Lower (Q P H : L4 →+ ℤ) (x : L4) :=
  Q x≤0 ∧ (Q x=0 → P x≤0) ∧ (Q x=0 → P x=0 → 0<H x)

theorem base_chart (ht : t=0 ∨ t=1) :
    ∃ v:V, ∃ j h k, S.Board v i j h k ∧
      S.sl j w=0 ∧ S.sl h w=0 ∧ S.sl k w=0 ∧
      Lower Q P H (S.step v j) ∧ Lower Q P H (S.step v h) ∧ Lower Q P H (S.step v k) := by
  have f := (S.finite_deck i 0).union (S.finite_deck i t)
  -- Use the explicit first tilt to preserve ties when both Q and P agree.
  obtain ⟨a,lex⟩ := Tests39.lex ((f.prod f).image (fun p=>p.2-p.1)) (asTone Q) (asTone P)
  let U := tip (asTone P) (asTone Q) a
  obtain ⟨G,ord'⟩ := Tests39.order f U (-asTone H)
  have o (x) (hx : x∈S.deck i 0 ∪ S.deck i t) (y) (hy : y∈S.deck i 0 ∪ S.deck i t)
      (h : Q x<Q y ∨ Q x=Q y ∧ (P x<P y ∨ P x=P y ∧ H y<H x)) : G x<G y := by
    apply ord' _ hx _ hy
    rcases h with l|⟨l,u|⟨u,v⟩⟩
    · left;apply sub_pos.mp;rw [←map_sub]
      apply lex _ ⟨(x,y),⟨hx,hy⟩,rfl⟩
      left;rw [map_sub];exact sub_pos.mpr (Int.cast_lt.mpr l)
    · left;apply sub_pos.mp;rw [←map_sub]
      apply lex _ ⟨(x,y),⟨hx,hy⟩,rfl⟩
      right
      rw [map_sub,map_sub,asTone_at,asTone_at,asTone_at,asTone_at,l]
      exact ⟨sub_self _,sub_pos.mpr (Int.cast_lt.mpr u)⟩
    right
    exact ⟨by simp only [U,tip_at,asTone_at,l,u],neg_lt_neg (Int.cast_lt.mpr v)⟩
  have maxG (x) (hx : x∈S.deck i t) (hne : x≠w) : G x<G w := by
    apply o x (.inr hx) w (.inr M.base)
    rcases M.outer x hx with h|⟨h,l⟩
    · exact .inl h
    refine .inr ⟨h,l.lt_or_eq.imp_right (fun g=>⟨g,?_⟩)⟩
    rcases lt_trichotomy (H x) (H w) with lt|eq|lt
    · exact (h.not_lt (M.down x hx lt).2).elim
    · have d := T.expand (x-w) (by
        have t := hx.2.trans M.base.2.symm
        unfold sl at t;rw [map_sub];omega)
      simp only [map_sub,h,g,eq,sub_self,zero_smul,zero_add] at d
      exact (hne (sub_eq_zero.mp d)).elim
    exact lt
  have hl : S.Loud i G := by
    have he := maxG y M.tip (by intro eq;have l:=M.h;rw [eq] at l;omega)
    refine ⟨w-y,?_,by rw [map_sub];exact (sub_pos.mpr he).ne'⟩
    have h := M.base.2.trans M.tip.2.symm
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
  have non (a:I) (ha : i≠a) (h₀ : S.level a v=0) : Lower Q P H (S.step v a) := by
    have hv : v.val∈S.deck i 0 := ⟨one_site.mpr (vertex v),L.i0⟩
    have he : v.val+S.step v a∈S.deck i 0 := ⟨S.unit_site v a,S.first_kept L.i0 ha⟩
    have b := L.bound he
    push_cast at b
    rw [zero_mul,add_zero] at b
    have h := mt (o v (.inl hv) _ (.inl he)) (not_lt.mpr b)
    rw [map_add,map_add,map_add] at h
    refine ⟨by omega,by omega,?_⟩
    intro hq hp
    by_contra! neg
    have g : H (S.step v a)=0 := by omega
    have u := T.expand _ (S.coeff_zero L.i0 ha)
    rw [g,hp,hq,zero_smul,zero_smul,zero_smul,zero_add,zero_add] at u
    have z := S.coeff_unit h₀
    rw [u,map_zero] at z;omega
  exact ⟨v,j,h,k,L.toBoard,xj,xh,xk,non _ L.ij L.j0,non _ L.ih L.h0,non _ L.ik L.k0⟩

end Edge35

end Oda.Concrete.Smooth
