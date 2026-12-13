import P49

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

namespace LastForty.Grid
open Oda.Exterior.CaseII
variable {α : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ}
  {X : α → L4} {o e r s : L4} {m : ℤ} {β : Bool}
variable {F : Grid S i B X β o e r s H P Q 1 0 m 1}
variable {a b u v w l p q : ℝ}
variable (M : F.Slopes z a b u v w l p q)
include M

variable (A : S.Team z i B N T X) [Fintype α] (R : S.Outside z i)
include A R

theorem Slopes.axis (h : F.Xten z → ¬F.Xboth z → ¬F.corner z) :
    Axis m a b u v w l p q (F.Xten z) (F.Xboth z) (F.exchange.Xboth z) :=
  ⟨M.first,M.second,M.far A R,fun hx hy=>M.obs A R hy (h hx hy)⟩

omit A R M [Fintype α] [Fintype I] in
theorem Slopes.ban (h₁ : Axis m a b u v w l p q (F.Xten z) (F.Xboth z) (F.exchange.Xboth z))
    (h₂ : Axis m b a l w v u q p (F.exchange.Xten z) (F.exchange.Xboth z) (F.Xboth z))
    (M : F.Slopes z a b u v w l p q) :
    a<m ∧ b<m ∧ v<u ∧ w<l := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast F.hc
  have h := no_extension hm M.hs M.ha M.hb M.hu M.hv M.hw M.hl M.hp M.hq h₁ h₂
  have k := no_extension hm M.symm.hs M.hb M.ha M.hl M.hw M.hv M.hu M.hq M.hp h₂ h₁
  obtain ⟨ha,hg⟩ := confinement M.hs M.hb M.hw (h₁.far h)
  obtain ⟨hb,hf⟩ := confinement M.symm.hs M.ha M.hv (h₂.far k)
  exact ⟨ha,hb,hf,hg⟩

omit M in
theorem forced_corner (F : Grid S i B X β o e r s H P Q 1 0 m 1) :
    (F.Xten z ∧ ¬F.Xboth z ∧ F.corner z) ∨
    (F.exchange.Xten z ∧ ¬F.exchange.Xboth z ∧ F.exchange.corner z) := by
  by_contra! h
  obtain ⟨a,b,u,v,w,l,p,q,M,hn⟩ := F.slopes A R
  have h₁ := M.axis A R (fun hx hy=>h.1 hx hy)
  have h₂ := M.symm.axis A R (fun hx hy=>h.2 hx hy)
  obtain ⟨ha,hb,hf,hg⟩ := M.ban h₁ h₂
  exact hn ha hb hf hg

end LastForty.Grid

end Oda.Concrete.Smooth
