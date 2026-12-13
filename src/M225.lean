import M224

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {m:L4→+ℤ} {s:ℤ} {P:Pane X n t} {Q:Pane X m s}
variable {p q u w:L4→+ℤ} {r l k a b:ℤ}

variable {c d:ℤ}

variable {ξ:Bool}

theorem Team.negative (A:S.Team z i B N T X) (R:S.Outside z i) (ξ:Bool)
    (hx:S.row i x=0) (hp:p x=1) : ∃l,B l=ξ ∧ N l x<0:=by
  have e:embed x≠0:=by
    intro h;have g:=congrArg (extend p) h
    rw[extend_at,hp,Int.cast_one,map_zero] at g;exact one_ne_zero g
  obtain ⟨⟨l,h⟩,hl⟩:=A.aim R ξ _ e (by rw[normal,extend_at,hx,Int.cast_zero])
  change extend (N l) (embed x)<0 at hl
  rw[extend_at,Int.cast_lt_zero] at hl;exact ⟨l,h,hl⟩

theorem Lines.bad (L:S.Lines i B P Q ξ p q u w) (A:S.Team z i B N T X) (R:S.Outside z i)
    (e:u Q.f=0) (h:q Q.f= -1):False:=by
  obtain ⟨l,hb,hh⟩:=A.negative R ξ L.bot.rf L.bot.wf
  have hq:=L.cross' (N l);rw[e,h,zero_mul,neg_one_mul,zero_add] at hq
  have h₁:=L.L.low.1;have h₂:=L.L.low.2.1;have h₃:=L.L.high.2.2.1;have h₄:=L.L.high.2.2.2
  simp only[Pane.f,map_sub] at hh hq
  have h₅:=congrArg (N l) P.corner;have h₆:=congrArg (N l) Q.corner
  rw[map_add,map_add] at h₅ h₆
  rcases L.L.list l with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl)
  · rw[h₁] at hb;cases ξ <;> contradiction
  · rw[h₂] at hb;cases ξ <;> contradiction
  · have :=A.below P.block.ac;omega
  · have :=A.below P.block.bd;omega
  · have :=A.below Q.block.ac.symm;omega
  · have :=A.below Q.block.bd.symm;omega
  · rw[h₃] at hb;cases ξ <;> contradiction
  rw[h₄] at hb;cases ξ <;> contradiction

end Oda.Concrete.Smooth

