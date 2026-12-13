import M158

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

theorem max_above (H:Rise A U r) (h:∀x,Summit A Q x → r < U x)
    (hl:l≤0) (hx:Summit A (-(tip (-Q) U l)) x):r < U x:=by
  obtain ⟨a,ha,_⟩:=H.top
  obtain ⟨y,hy,hq⟩:=Finset.exists_max_image H.fin.toFinset Q
      (H.fin.toFinset_nonempty.mpr ⟨a,ha⟩)
  have top:Summit A Q y:=⟨H.fin.mem_toFinset.mp hy,fun b hb=>hq _ (H.fin.mem_toFinset.mpr hb)⟩
  by_contra! hn
  have h₁:=h _ top;have h₂:=hx.2 _ top.1
  simp only [AddMonoidHom.neg_apply,tip_at] at h₂
  have h₃:=mul_nonneg_of_nonpos_of_nonpos hl (sub_nonpos.mpr (hn.trans h₁.le))
  apply hn.not_gt
  apply h;refine ⟨hx.1,fun b hb=>(top.2 _ hb).trans ?_⟩
  linarith only [h₂,h₃]

theorem max_below (H:Rise A U r) (h:∀x,Summit A Q x → U x≤r)
    (hl:0≤l) (hx:Summit A (-(tip (-Q) U l)) x):U x≤r:=by
  obtain ⟨a,ha,_⟩:=H.top
  obtain ⟨y,hy,hq⟩:=Finset.exists_max_image H.fin.toFinset Q
      (H.fin.toFinset_nonempty.mpr ⟨a,ha⟩)
  have top:Summit A Q y:=⟨H.fin.mem_toFinset.mp hy,fun b hb=>hq _ (H.fin.mem_toFinset.mpr hb)⟩
  by_contra! hn
  have h₁:=h _ top;have h₂:=hx.2 _ top.1
  simp only [AddMonoidHom.neg_apply,tip_at] at h₂
  have h₃:=mul_nonneg hl (sub_nonneg.mpr (h₁.trans hn.le))
  apply hn.not_ge
  apply h;refine ⟨hx.1,fun b hb=>(top.2 _ hb).trans ?_⟩
  linarith only [h₂,h₃]

theorem braid_turns (HA:Rise A U r) (HE:Rise E U r)
    (h₁:∀x,Summit A V₁ x → r < U x) (h₂:∀x,Summit E (-V₁) x → r < U x)
    (h₃:∀x,Summit A V₂ x → U x≤r) (h₄:∀x,Summit E (-V₂) x → U x≤r):
    ∃t∈Set.Ioo (0:ℝ) 1,∃l,Turns A U r (tip (braid V₁ V₂ t) U l) ∧
      Turns E U r (-(tip (braid V₁ V₂ t) U l)):=by
  have e₁:HA.slope V₁<0:=HA.lower (by rw[tip_zero];exact h₁)
  have e₂:0<HA.slope V₂:=HA.upper (by rw[tip_zero];exact h₃)
  apply disk_turns HA HE
  · intro x hh
    have h:=max_above (x:=x) HE h₂ e₁.le
    rw[neg_neg] at h;exact h hh
  intro x hh
  have h:=max_below (x:=x) HE h₄ e₂.le
  rw[neg_neg] at h;exact h hh

end Oda.Concrete.Smooth

