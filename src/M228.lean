import M227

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
variable {F G:Tone} {x₀ x₁ y₀ y₁:L4} {r s' k' ρ:ℝ}
namespace Road
variable (L:S.Road i B P Q ξ p q u w a b c d)
include L

omit [Fintype I]

theorem mirror:S.Road i B Q P (!ξ) q p w u a c b d:=
  ⟨L.toLines.mirror,L.pos,L.ye,L.yf,L.xe,L.xf,L.we,L.wf,L.ue,L.uf,
    by rw[mul_comm];exact L.det,L.cn,L.bn,L.fork.imp_right (fun h=>h.symm)⟩

theorem spin :
    S.Triad i n P.reversal.e P.reversal.f (X Q.reversal.a-X P.reversal.a)
      (twirl n (X Q.d-X P.d) u) (twirl n (X Q.d-X P.d) q):=by
  rw[P.rev_e,P.rev_f]
  apply L.bot.twirl
  · rw[P.rev_a,Q.rev_a]
    have h:=L.bot.rg;rw[map_sub] at h
    rw[map_sub,map_add,map_add,map_add,map_add,L.bot.re,L.bot.rf,L.top.re,L.top.rf];omega
  rw[P.rev_a,Q.rev_a,map_sub,map_add,map_add,map_add,map_add,L.bot.ne,L.bot.nf,L.L.horiz.1,
    L.L.horiz.2,L.L.height,P.block.one];omega

theorem reflect :
    S.Road i B P.reversal Q.reversal (!ξ) (twirl m (X P.d-X Q.d) p) (twirl n (X Q.d-X P.d) q)
      (twirl n (X Q.d-X P.d) u) (twirl m (X P.d-X Q.d) w) a b c d:=by
  refine ⟨⟨⟨L.L.D,L.L.row,L.L.base,L.L.low.rev,L.L.high.rev⟩,L.spin,L.mirror.spin⟩,
    L.pos,?_,?_,?_,?_,?_,?_,?_,?_,L.det,L.bn,L.cn,L.fork⟩
  · rw[P.rev_e,twirl_at' _ _ _ _ L.L.mirror.horiz.1,L.xe]
  · rw[P.rev_f,twirl_at' _ _ _ _ L.L.mirror.horiz.2,L.xf]
  · rw[Q.rev_e,twirl_at' _ _ _ _ L.L.horiz.1,L.ye]
  · rw[Q.rev_f,twirl_at' _ _ _ _ L.L.horiz.2,L.yf]
  · rw[Q.rev_e,twirl_at' _ _ _ _ L.L.horiz.1,L.ue]
  · rw[Q.rev_f,twirl_at' _ _ _ _ L.L.horiz.2,L.uf]
  · rw[P.rev_e,twirl_at' _ _ _ _ L.L.mirror.horiz.1,L.we]
  rw[P.rev_f,twirl_at' _ _ _ _ L.L.mirror.horiz.2,L.wf]

theorem tilt : q (X Q.d-X P.d)=a+c-1:=by
  rw[map_sub,Q.d_eq,P.d_eq,map_add,map_add,map_add,map_add,L.ye,L.yf,L.bot.we,L.bot.wf,
    L.toLines.path.2];ring

theorem reverse_y (x:L4):twirl n (X Q.d-X P.d) q x-twirl n (X Q.d-X P.d) q (X P.reversal.a)
      =1+(a+c-1)*(n x-t)-(q x-q (X P.a)):=by
  rw[twirl_at,twirl_at,L.tilt,P.rev_a,map_add,map_add,map_add,map_add,L.bot.we,L.bot.wf,L.bot.ne,
    L.bot.nf,P.block.one];ring

end Road

end Oda.Concrete.Smooth

