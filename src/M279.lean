import M278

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

theorem Team.tone_tie [Fintype α] (A:S.Team z i B N T X) (R:S.Outside z i)
    {l d:α} (hne:d≠l) (e:F (X l)=F (X d))
    (hx:Summit (S.RingSites z i (B l)) F x):F (X l)≤F x:=by
  by_contra! hn
  have hd:=(finite_ring R.one (B l)).image (fun y=>X l-y)
  obtain ⟨n,H,E⟩:=Tests39.solve_linear {X l-X d} hd (F:=F) (by
    intro u hu
    obtain ⟨y,hy,rfl⟩:=hu
    rw[map_sub];exact sub_pos.mpr ((hx.2 _ hy).trans_lt hn))
    (by intro u hu;rw[Finset.mem_singleton.mp hu,map_sub,e,sub_self])
  have hg:=E _ (Finset.mem_singleton_self _)
  rw[map_sub,sub_eq_zero] at hg
  obtain ⟨y,hy,ey⟩:=A.level_reach R hne hg.le
  have hl:=H _ ⟨y,hy,rfl⟩
  rw[map_sub] at hl;omega

omit [Fintype I] in
theorem summit_march {x y:L4}
    (hx:Summit (S.RingSites z i ξ) F x)
    (hy:Summit (S.RingSites z i ξ) F y)
    (ex:n x≤t) (ey:t<n y):S.March z i ξ n t F x y:=by
  exact ⟨⟨hx.1,fun _ _ ⟨_,hv,h⟩=>h.le.trans (hx.2 _ hv.1)⟩,
    ⟨hy.1,fun _ _ ⟨_,hv,h⟩=>h.le.trans (hy.2 _ hv.1)⟩,ex,ey⟩

end Oda.Concrete.Smooth

