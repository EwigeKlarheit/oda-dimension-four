import M222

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
namespace Lines
variable (L:S.Lines i B P Q ξ p q u w)
include L

omit [Fintype I] in
theorem divides : p P.e ∣ q Q.e:=by
  have g:=(L.cross p).symm.trans L.top.we
  have h:=(L.cross' p).symm.trans L.top.wf
  refine ⟨q Q.e*u Q.f-u Q.e*q Q.f,?_⟩
  linarith only [congrArg (fun x=>q Q.e*x) h,congrArg (fun x=>q Q.f*x) g]

omit [Fintype I] in
theorem matched (hp:0≤p P.e) (hq:0≤q Q.e) : p P.e=q Q.e:=
  Int.dvd_antisymm hp hq L.divides L.mirror.divides

theorem nonzero [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i) :p P.e≠0:=by
  intro hp
  have e:=L.mirror.cross' q
  rw[L.bot.wf] at e
  have hq:q Q.e=0:=by have := L.divides;rw[hp,zero_dvd_iff] at this;exact this
  rw[hq,mul_zero,zero_add] at e
  have h:=Int.isUnit_iff.mp (isUnit_of_mul_isUnit_right (by rw[←e];exact isUnit_one :
    IsUnit (p P.f*q Q.f)))
  rcases h with h|h
  · exact L.L.parallel A R L.bot.we L.bot.wf hq (.inl ⟨h,L.path.2.symm⟩)
  exact L.L.parallel A R (p:=q+n) (by simp[L.bot.we,L.bot.ne])
    (by simp[L.bot.wf,L.bot.nf]) (by simp[hq,L.L.horiz.1]) (.inr
      ⟨by simp[h,L.L.horiz.2],by simp[L.path.2,L.L.height,P.block.one,add_assoc]⟩)

omit [Fintype I] in
theorem chart (he:p P.e=q Q.e) (ha:0<p P.e):
    u Q.e= -p P.f ∧ w P.e= -q Q.f ∧ u Q.f=w P.f ∧
    p P.f*q Q.f + p P.e*u Q.f=1:=by
  have g:=(L.cross p).symm.trans L.top.we
  have h:=(L.cross' p).symm.trans L.top.wf
  have k:=(L.mirror.cross q).symm.trans L.bot.we
  have f:=(L.mirror.cross' q).symm.trans L.bot.wf
  rw[←he] at g k f
  exact ⟨mul_left_cancel₀ ha.ne' (by linarith only [g]),
    mul_left_cancel₀ ha.ne' (by linarith only [k]),
    mul_left_cancel₀ ha.ne' (by linarith only [h,f]),by linarith only [h]⟩

end Lines

end Oda.Concrete.Smooth

