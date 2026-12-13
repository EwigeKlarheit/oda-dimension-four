import M78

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

theorem tip_zero (Q U:Tone):tip Q U 0=Q:=by simp[tip]

namespace Rise

variable (H:Rise A U r)
include H

theorem upper (h:∀x,Summit A (tip Q U l) x→ U x ≤ r) : l < H.slope Q:=by
  obtain ⟨⟨y,hy,hb⟩,_⟩:=H.cross Q
  by_contra! hc
  have hf:=H.fin
  obtain ⟨x,hx₁,hx₂⟩:=Finset.exists_max_image hf.toFinset (tip Q U l)
    (hf.toFinset_nonempty.mpr ⟨y,hy.1⟩)
  have hx:Summit A (tip Q U l) x:=⟨hf.mem_toFinset.mp hx₁,fun a ha=>hx₂ _ (hf.mem_toFinset.mpr ha)⟩
  have ht:=h _ hx
  have h₁:=hy.2 _ hx.1
  have h₂:=hx.2 _ hy.1
  rw [tip_at,tip_at] at h₁ h₂
  have he:tip Q U l x=tip Q U l y:=by
    rw [tip_at,tip_at]
    nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr (ht.trans hb.le))]
  exact hb.not_ge (h _ ⟨hy.1,fun a ha=>(hx.2 a ha).trans_eq he⟩)

theorem positive (h:Orders A U r (-Q)) : 0<H.slope Q:=by
  refine H.upper ?_
  rw[tip_zero]
  intro x hx
  by_contra! he
  obtain ⟨y,hy⟩:=H.bot
  have :=h x ⟨hx.1,he⟩ y hy
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,neg_lt_neg_iff] at this
  exact this.not_ge (hx.2 _ hy.1)

theorem negative (h:Orders A U r Q) : H.slope Q<0:=by
  refine H.lower ?_
  rw[tip_zero]
  intro y hy
  by_contra! he
  obtain ⟨x,hx⟩:=H.top
  exact (h x hx y ⟨hy.1,he⟩).not_ge (hy.2 _ hx.1)

end Rise

end Oda.Concrete.Smooth

