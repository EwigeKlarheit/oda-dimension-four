import M270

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
variable (L:S.Road i B P Q ξ p q u w a 1 1 0)
include L

theorem polar [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i):
    ∃ρ:ℝ,0≤ρ ∧ ∀F G:Tone,∀r s':ℝ,
      Focus n u q ρ r F→Focus n u q ρ s' G→
      S.RingChange z i ξ n t F→S.RingChange z i (!ξ) n t (-G)→s'<r:=by
  obtain ⟨h,hh,e,f,w⟩:=A.critical P
  refine ⟨h,hh,fun F G r s' D E H K=>?_⟩
  obtain ⟨h₁,h₂⟩:=L.barrier D A R hh H e
  obtain ⟨h₃,h₄⟩:=L.reflect.barrier (L.refocus E) A R hh K f
  rcases w with h|h
  · linarith only [h₃,h₂ h]
  linarith only [h₁,h₄ h]

omit [Fintype I] in
theorem align:
    S.Road i B P Q ξ (q+a • u) q u (-u) a 1 1 0:=by
  have fe:w P.e= -1:=L.we
  have ff:w P.f=0:=by rw[L.wf,neg_zero]
  have h:S.row i (X P.a-X Q.a)=0:=L.top.rg
  have g:u (X P.a-X Q.a)=0:=by rw[←neg_sub,map_neg,L.bot.ug,neg_zero]
  have g':q (X P.a-X Q.a)=0:=by rw[←neg_sub,map_neg,L.bot.wg,neg_zero]
  refine ⟨⟨L.L,L.bot,⟨L.top.re,L.top.rf,h,L.top.ne,L.top.nf,L.top.ng,?_,?_,?_,?_,?_,?_,?_⟩⟩,
    L.pos,?_,?_,L.ye,L.yf,L.ue,L.uf,?_,?_,L.det,L.bn,L.cn,L.fork⟩
  · simp[L.ue]
  · simp[L.uf]
  · simp[g]
  · simp[L.ue,L.ye]
  · simp[L.uf,L.yf]
  · simp[g,g']
  · intro v hv
    have v₀:=L.toLines.adjust w hv
    have gw:=L.top.ug;rw[←neg_sub,map_neg,neg_eq_zero] at gw
    rw[fe,ff,gw] at v₀
    have v₁:=L.toLines.top_slide hv
    rw[L.xe,L.xf] at v₁
    rw[AddMonoidHom.neg_apply,←show w v= -u v by linarith,
      show (q+a • u) v=p v by simp only[AddMonoidHom.add_apply,AddMonoidHom.smul_apply,zsmul_eq_mul,Int.cast_id];linarith]
    exact L.top.expand v hv
  · simp[L.bot.we,L.bot.ue]
  · simp[L.bot.wf,L.bot.uf]
  · simp[L.bot.ue]
  simp[L.bot.uf]

end Road

end Oda.Concrete.Smooth

