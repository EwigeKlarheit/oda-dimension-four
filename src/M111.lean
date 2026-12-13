import M110

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

variable {a b c d e f g p q z : L4} {m:ℤ}

variable {F' : Tone} {b : Bool}

theorem Rise.aim (H:Rise A U r) (O:Orders A U r F) (b:Bool):
    ∃a:ℝ,0<a ∧ Turns A U r (aiming U F b a):=by
  cases b
  · have he:aiming U F false (-H.slope F)=tip F U (H.slope F):=by
      apply AddMonoidHom.ext;intro x
      change -(spur U F _ x)=_
      rw[spur_at,tip_at];ring
    exact ⟨_,neg_pos.mpr (H.negative O),he.symm ▸ H.cross F⟩
  exact ⟨_,H.positive (Q:=-F) (by rwa [neg_neg]),H.cross (-F)⟩

omit [Fintype I] in
theorem Rise.nontriv (H:Rise (S.plank i j t 0) U r)
    (O:Orders (S.plank i j t 0) U r (-F)) (hl:0<l) (b:Bool):
    ∃d,S.Walk i j d ∧ aiming U F b l d≠0:=by
  obtain ⟨x,hx⟩:=H.top
  obtain ⟨y,hy⟩:=H.bot
  have h₁:=O _ hx _ hy
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at h₁
  have he:0<spur U F l (x-y):=by
    rw[map_sub,spur_at,spur_at]
    linarith only [h₁,mul_lt_mul_of_pos_left (hy.2.trans_lt hx.2) hl]
  exact ⟨x-y,plank_delta hx.1 hy.1,by cases b; exact neg_ne_zero.mpr he.ne';exact he.ne'⟩

end Oda.Concrete.Smooth

