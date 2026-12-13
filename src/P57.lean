import P56

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace Ridge38
variable {A : Set L4} {F G : Tone} {y : L4} {m n : ℤ}

variable {e r s : L4}
namespace Shore
variable (M : Pit (S.deck i t) H P Q w) (D : Turn (S.deck i t) H P Q w F)
  (L : Shore S i j h k v w F) (ht : t=0 ∨ t=1) (U : S.Triad i H e r s P Q)

include M D L ht U

theorem drop :
    t=1 ∧ ∃ g a b c d, ∃ u y':V, Drop S i j g a b v u y' w H c d := by
  obtain ⟨l,a,b,B,ha,hb⟩ := board_min L.1.i0 H
  have hz (n : I) (hn : S.level n v=0) (hi : i≠n) : S.sl n w=0 := by
    rcases L.1.all_rows hn with rfl|rfl|rfl|rfl
    · contradiction
    · exact L.2.1
    · exact L.2.2.1
    exact L.2.2.2
  obtain ⟨x,hx,hl⟩ := M.down
  obtain ⟨ht',g,c,d,u,y',T,h⟩ := transfer B ha hb ht M.base.2 hz hx hl (by
    intro x hx hl
    have p := L.charge M D ht U hx hl
    rcases B.all_rows L.1.j0 with eq|eq|eq|eq
    · exact (L.1.ij eq.symm).elim
    · exact .inl (eq ▸ p)
    · exact .inr (.inl (eq ▸ p))
    exact .inr (.inr (eq ▸ p)))
  subst ht'
  rcases h with h|h
  · obtain ⟨rfl,E⟩ := pick T ha hb M.base.2 hz h M.down L.1.j0 L.1.ij
      (fun _ hx hy=>L.charge M D ht U hx hy)
    exact ⟨rfl,_,_,_,_,_,_,_,E⟩
  obtain ⟨rfl,E⟩ := pick T.swap hb ha M.base.2 hz h M.down L.1.j0 L.1.ij
    (fun _ hx hy=>L.charge M D ht U hx hy)
  exact ⟨rfl,_,_,_,_,_,_,_,E⟩

end Shore

namespace Drop
variable {u y' : V} (T : Drop S i j g h k v u y' w H c d)
include T

theorem eval (R : L4 →+ ℤ) (hx : x ∈ S.deck i 1) :
    count R w x = S.sl j x * R (S.step v j) + S.sl h x * R (S.step v h)
      + S.sl k x * R (S.step v k) := by
  have a := T.tri.base.loss R x
  have b := T.tri.base.loss R w
  rw [T.zero.1,T.zero.2.1,T.zero.2.2,T.wi] at b
  rw [hx.2] at a
  unfold speed at a b
  unfold count
  linear_combination b - a

theorem unique {l:I} (hl : S.sl l w=0)
    (hc : ∀ x∈S.deck i 1, H x<H w → 1<S.sl l x) : l=j := by
  have eq : w=u.val :=
    T.tri.base.eq (T.wi.trans T.tri.on_i.symm) (T.zero.1.trans T.tri.east.j0.symm)
      (T.zero.2.1.trans T.tri.east.h0.symm) (T.zero.2.2.trans T.tri.east.k0.symm)
  obtain ⟨x,hx,hi,hj,hh,hk⟩ := T.tri.one_cost (t:=1) (s:=c) (by decide)
    (by have := T.big;omega) le_rfl
  have h := T.eval H (x:=x) ⟨hx,hi⟩
  rw [hj,hh,hk,one_mul,zero_mul] at h
  have n := hc x ⟨hx,hi⟩ (by unfold count at h;have := T.neg;omega)
  rw [eq] at hl
  rcases T.tri.east.all_rows hl with e|e|e|e
  · rw [e,T.tri.plane,hi,hj,hh,hk,mul_one,mul_zero] at n;omega
  · exact e
  · rw [e,hh] at n;omega
  rw [e,hk] at n;omega

end Drop

end Ridge38

end Oda.Concrete.Smooth
