/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Generic and maximal rank of 3-tensors

The rank of a tensor $T \in \mathbb{C}^{m_1} \otimes \mathbb{C}^{m_2} \otimes \mathbb{C}^{m_3}$ is
the least $r$ such that $T$ is a sum of $r$ decomposable tensors $a \otimes b \otimes c$. Mathlib
records such a tensor as a `Holor ℂ [m₁, m₂, m₃]` and its rank as `Holor.cprank`.

Two basic invariants of the format $(m_1, m_2, m_3)$ are the *generic rank*
$\operatorname{grank}(m_1, m_2, m_3)$, the rank of a generic tensor, and the *maximal rank*
$\operatorname{mrank}(m_1, m_2, m_3)$, the largest rank attained by a tensor of that format.

Counting parameters gives the lower bound
$\operatorname{grank}(m_1, m_2, m_3) \geq r_0(m_1, m_2, m_3) :=
\lceil m_1m_2m_3 / (m_1 + m_2 + m_3 - 2) \rceil$. Once $m_3$ exceeds $(m_1-1)(m_2-1)$ the generic
rank is known to be $\min(m_3, m_1m_2)$, so the interesting case is the *critical range*
$3 \leq m_1 \leq m_2 \leq m_3 \leq (m_1-1)(m_2-1)$ [Fri12, Conjecture 5.1; BFZ24, (4.14)]. There
the bound $r_0$ is attained in every case that has been settled, except for the formats
$(3, 2p+1, 2p+1)$, where the generic rank is $r_0 + 1$. Friedland's conjecture, stated here as
`isGenericRank_of_le_critical`, is that these are the only exceptions. The boundary case
$m_3 = (m_1-1)(m_2-1)$ is settled in [Fri12, Corollary 6.4(2)] and recorded as
`isGenericRank_of_eq_critical`.

The maximal rank is much less well understood. It is known for the formats
$2 \times m \times n$ and for a range of small formats, but no formula is known even for
$(n, n, n)$, and $\operatorname{mrank}(3, 3, 5)$ is undetermined.

Tensor rank is invariant under permuting the three factors, but `Holor ℂ [m₁, m₂, m₃]` and its
permutations are different types and Mathlib has no transport lemma between them. Each statement
below therefore writes the format in the order its own source uses.

*References:*
* [Fri12] S. Friedland, *On the generic and typical ranks of 3-tensors*, Linear Algebra Appl. 436
  (2012), 478-497, https://doi.org/10.1016/j.laa.2011.05.008
  ([arxiv/0805.3777](https://arxiv.org/abs/0805.3777)). Conjecture 5.1, and the survey of known
  values in Section 5.
* [BFZ24] W. Bruzda, S. Friedland, K. Życzkowski, *Rank of a tensor and quantum entanglement*,
  Linear Multilinear Algebra 72 (2024), 1796-1859,
  https://doi.org/10.1080/03081087.2023.2211717
  ([arxiv/1912.06854v4](https://arxiv.org/pdf/1912.06854v4)). A survey; the numbering used below is
  that of the arXiv v4 PDF. Conjecture 4.12 restates [Fri12, Conjecture 5.1], and Sections 4.5
  and 4.6 collect the current status.
* [CGG02] M. V. Catalisano, A. V. Geramita, A. Gimigliano, *Ranks of tensors, secant varieties of
  Segre varieties and fat points*, Linear Algebra Appl. 355 (2002), 263-285,
  https://doi.org/10.1016/S0024-3795(02)00352-X. Used for `isGenericRank_of_gt_critical`.
* [Str83] V. Strassen, *Rank and optimal computation of generic tensors*, Linear Algebra Appl.
  52/53 (1983), 645-685, https://doi.org/10.1016/0024-3795(83)80041-X. Used for
  `isGenericRank_three_even` and `isGenericRank_three_odd`.
* [AOP09] H. Abo, G. Ottaviani, C. Peterson, *Induction for secant varieties of Segre varieties*,
  Trans. Amer. Math. Soc. 361 (2009), 767-792, https://doi.org/10.1090/S0002-9947-08-04725-9.
  Used for `isGenericRank_four`.
* [Lic85] T. Lickteig, *Typical tensorial rank*, Linear Algebra Appl. 69 (1985), 95-120,
  https://doi.org/10.1016/0024-3795(85)90070-9. Used for `isGenericRank_cube`.
* [AS79] M. D. Atkinson, N. M. Stephens, *On the maximal multiplicative complexity of a family of
  bilinear forms*, Linear Algebra Appl. 27 (1979), 1-8,
  https://doi.org/10.1016/0024-3795(79)90026-0. Used for `isMaxRank_two`,
  `cprank_le_of_three_slices`, `cprank_le_of_square_slices`, `isMaxRank_of_le_min` and
  `isMaxRank_three_three_five_bounds`.
* [JaJa79] J. JáJá, *Optimal evaluation of pairs of bilinear forms*, SIAM J. Comput. 8 (1979),
  443-462, https://doi.org/10.1137/0208037, and J. B. Kruskal, *Rank, decomposition, and
  uniqueness for 3-way and N-way arrays*, in Multiway Data Analysis, North-Holland (1989), 7-18.
  Cited by [Fri12] for `isMaxRank_two`.
* [SMS10] T. Sumi, M. Miyazaki, T. Sakata, *About the maximal rank of 3-tensors over the real and
  the complex number field*, Ann. Inst. Statist. Math. 62 (2010), 807-822,
  https://doi.org/10.1007/s10463-010-0294-5 ([arxiv/0806.4048](https://arxiv.org/abs/0806.4048)).
  Theorem 4.5 proves the first of the two bounds that [AS79] states without proof; Proposition
  4.9(1) is the special case used for `isMaxRank_three`.
* [Ki26] K. Kitamura, *A Lean proof that the maximal rank of complex $3 \times 3 \times 5$
  tensors is 6*, GitHub repository (2026), https://github.com/KitaKen1/mrank-3-3-5-lean. Used
  for `isMaxRank_three_three_five`.
* [BT15] G. Blekherman, Z. Teitler, *On maximum, typical and generic ranks*, Math. Ann. 362
  (2015), 1021-1031, https://doi.org/10.1007/s00208-014-1150-3
  ([arxiv/1402.2371](https://arxiv.org/abs/1402.2371)), Theorem 1. Used for
  `isMaxRank_le_two_mul_isGenericRank`.
-/

@[expose] public section

namespace Arxiv.«0805.3777»

/-- The space of complex tensors of a fixed format, topologised as the finite-dimensional complex
vector space that it is. -/
noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

/--
`IsGenericRank ds r` says that `r` is the generic rank of complex tensors of format `ds`: the
tensors of rank `r` contain a dense open set.

This is the form the sources establish: the tensors of rank other than the generic rank lie in a
proper algebraic subset [Fri12, Theorem 3.4]. It determines `r` uniquely, by
`IsGenericRank.unique`.
-/
def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

/--
`IsMaxRank ds r` says that `r` is the maximal rank of a complex tensor of format `ds`: every such
tensor has rank at most `r`, and some tensor has rank `r`.
-/
def IsMaxRank (ds : List ℕ) (r : ℕ) : Prop :=
  IsGreatest (Set.range fun T : Holor ℂ ds => T.cprank) r

/-- A tensor has rank `0` exactly when it is zero. -/
theorem cprank_eq_zero_iff {ds : List ℕ} (T : Holor ℂ ds) : T.cprank = 0 ↔ T = 0 := by
  classical
  constructor
  · intro h
    have h0 : Holor.CPRankMax 0 T := by
      unfold Holor.cprank at h
      have hspec := Nat.find_spec (p := fun n => Holor.CPRankMax n T)
        (H := ⟨ds.prod, Holor.cprankMax_upper_bound T⟩)
      rwa [show (Nat.find _ : ℕ) = 0 from h] at hspec
    cases h0 with
    | zero => rfl
  · rintro rfl
    have : (0 : Holor ℂ ds).cprank ≤ 0 := by
      unfold Holor.cprank
      exact Nat.find_min' _ Holor.CPRankMax.zero
    omega

/-- The maximal rank of a tensor of format `ds` is at most `ds.prod`. -/
theorem IsMaxRank.le_prod {ds : List ℕ} {r : ℕ} (hr : IsMaxRank ds r) : r ≤ ds.prod := by
  obtain ⟨T, hT⟩ := hr.1
  exact hT ▸ Holor.cprank_upper_bound T

/-- There is at most one generic rank. -/
theorem IsGenericRank.unique {ds : List ℕ} {r r' : ℕ} (hr : IsGenericRank ds r)
    (hr' : IsGenericRank ds r') : r = r' := by
  obtain ⟨U, hU, hUd, hUr⟩ := hr
  obtain ⟨V, hV, hVd, hVr⟩ := hr'
  obtain ⟨T, hTU, hTV⟩ := hVd.inter_open_nonempty U hU hUd.nonempty
  rw [← hUr T hTU, hVr T hTV]

/-- The generic rank is at most the maximal rank [Fri12, (4.3)]. -/
theorem IsGenericRank.le_of_isMaxRank {ds : List ℕ} {r R : ℕ} (hr : IsGenericRank ds r)
    (hR : IsMaxRank ds R) : r ≤ R := by
  obtain ⟨U, hU, hUd, hUr⟩ := hr
  obtain ⟨T, hT⟩ := hUd.nonempty
  exact hUr T hT ▸ hR.2 ⟨T, rfl⟩

/-- The maximal rank of a $1 \times 1 \times 1$ tensor is `1`. -/
theorem isMaxRank_one : IsMaxRank [1, 1, 1] 1 := by
  set S : Holor ℂ [1, 1, 1] := fun _ => 1 with hS
  refine ⟨⟨S, ?_⟩, ?_⟩
  · show S.cprank = 1
    have hle : S.cprank ≤ 1 := by simpa using Holor.cprank_upper_bound S
    have hne : S.cprank ≠ 0 := by
      rw [Ne, cprank_eq_zero_iff]
      intro h
      exact one_ne_zero (congrFun h ⟨[0, 0, 0], by simp⟩)
    omega
  · rintro y ⟨T, rfl⟩
    simpa using Holor.cprank_upper_bound T

/-- The generic rank of an $m \times n$ matrix is $\min(m, n)$: the 2-tensor case. -/
theorem isGenericRank_matrix (m n : ℕ) : IsGenericRank [m, n] (min m n) := by
  classical
  let k := min m n
  let idx (i : Fin m) (j : Fin n) : HolorIndex [m, n] := ⟨[i.1, j.1], by simp [i.2, j.2]⟩
  let sub (T : Holor ℂ [m, n]) : Matrix (Fin k) (Fin k) ℂ :=
    fun i j => T (idx ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩
      ⟨j.1, lt_of_lt_of_le j.2 (min_le_right m n)⟩)
  have h1d : ∀ {d : ℕ} (v : Holor ℂ [d]), Holor.CPRankMax1 v := fun {d} v => by
    have hv : v = Holor.mul v (fun _ => (1 : ℂ) : Holor ℂ []) := by
      funext ⟨_, hl⟩; cases hl with
      | cons _ h2 => cases h2; simp [Holor.mul, HolorIndex.take]
    rw [hv]; exact Holor.CPRankMax1.cons v _ (Holor.CPRankMax1.nil _)
  have hle : ∀ T : Holor ℂ [m, n], T.cprank ≤ k := fun T => by
    refine le_min ?_ ?_
    · have hm : Holor.CPRankMax m T := by
        rw [← Holor.sum_unitVec_mul_slice T]
        simpa [Finset.card_range] using Holor.cprankMax_sum (Finset.range m).attach
          (fun i => Holor.mul (Holor.unitVec m i.1) (Holor.slice T i.1 (Finset.mem_range.1 i.2)))
          fun i _ => Holor.cprankMax_1 (Holor.CPRankMax1.cons _ _ (h1d _))
      exact Nat.find_min' _ hm
    · have hcol : T = ∑ j ∈ (Finset.range n).attach, Holor.mul
          (fun t : HolorIndex [m] => T ⟨t.1 ++ [j.1], by
            rcases t with ⟨_, hl⟩; cases hl with
            | cons h1 h2 =>
              cases h2
              exact List.Forall₂.cons h1 (List.Forall₂.cons (Finset.mem_range.1 j.2) .nil)⟩)
          (Holor.unitVec n j.1) := by
        apply Holor.slice_eq; funext i hi; rw [← Holor.slice_sum]
        apply Holor.slice_eq; funext j hj; rw [← Holor.slice_sum]
        rw [Finset.sum_eq_single ⟨j, Finset.mem_range.2 hj⟩]
        · funext ⟨_, hl⟩; cases hl
          simp [Holor.slice, Holor.mul, Holor.unitVec, HolorIndex.take, HolorIndex.drop]
        · intro x _ hxj; funext ⟨_, hl⟩; cases hl
          have : x.1 ≠ j := fun h => hxj (Subtype.ext h)
          simp [Holor.slice, Holor.mul, Holor.unitVec, HolorIndex.drop, Ne.symm this]; rfl
        · intro h; exact absurd (Finset.mem_attach _ _) h
      have hn : Holor.CPRankMax n T := by
        rw [hcol]
        simpa [Finset.card_range] using Holor.cprankMax_sum (Finset.range n).attach _
          fun j _ => Holor.cprankMax_1 (Holor.CPRankMax1.cons _ _ (h1d _))
      exact Nat.find_min' _ hn
  have hge : ∀ {r : ℕ} {T : Holor ℂ [m, n]}, Holor.CPRankMax r T → (sub T).rank ≤ r := by
    intro r; induction r with
    | zero => intro T hT; cases hT; exact Matrix.rank_zero.le
    | succ r ih =>
      intro T hT; cases hT with
      | succ _ x y hx hy =>
        have hsub_add : sub (x + y) = sub x + sub y := rfl
        have hadd : (sub x + sub y).rank ≤ (sub x).rank + (sub y).rank := by
          have hs : (sub x + sub y).mulVecLin.range ≤
              (sub x).mulVecLin.range ⊔ (sub y).mulVecLin.range := by
            rintro _ ⟨v, rfl⟩; rw [Matrix.mulVecLin_apply, Matrix.add_mulVec]
            exact Submodule.add_mem_sup (LinearMap.mem_range_self _ v)
              (LinearMap.mem_range_self _ v)
          have := Submodule.finrank_sup_add_finrank_inf_eq
            (sub x).mulVecLin.range (sub y).mulVecLin.range
          have := Submodule.finrank_mono hs; simp only [Matrix.rank]; omega
        have hx1 : (sub x).rank ≤ 1 := by
          cases hx with
          | cons a b _ =>
            have hfac : sub (Holor.mul a b) = Matrix.of (fun (i : Fin k) (_ : Fin 1) =>
                  a ⟨[i.1], by simp [lt_of_lt_of_le i.2 (min_le_left m n)]⟩) *
                Matrix.of (fun (_ : Fin 1) (j : Fin k) =>
                  b ⟨[j.1], by simp [lt_of_lt_of_le j.2 (min_le_right m n)]⟩) := by
              ext i j
              simp [sub, idx, Holor.mul, HolorIndex.take, HolorIndex.drop, Matrix.mul_apply]
            rw [hfac]
            exact (Matrix.rank_mul_le_left _ _).trans (by simpa using
              (Matrix.of (fun (i : Fin k) (_ : Fin 1) =>
                a ⟨[i.1], by simp [lt_of_lt_of_le i.2 (min_le_left m n)]⟩)).rank_le_card_width)
        have := ih hy; rw [hsub_add]; omega
  refine ⟨{T | (sub T).det ≠ 0}, isOpen_compl_singleton.preimage
      (Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j =>
        continuous_apply (idx ⟨i.1, lt_of_lt_of_le i.2 (min_le_left m n)⟩
          ⟨j.1, lt_of_lt_of_le j.2 (min_le_right m n)⟩))),
      ?_, fun T hT => ?_⟩
  · intro T
    let I₀ : Holor ℂ [m, n] := fun t => if t.1.head? = t.1.tail.head? then 1 else 0
    have hdet : ∀ t : ℂ, (sub (T + t • I₀)).det = (-sub T).charpoly.eval t := fun t => by
      have hM : sub (T + t • I₀) = Matrix.scalar (Fin k) t - (-sub T) := by
        ext i j
        change T (idx _ _) + t * I₀ (idx _ _) = (if i = j then t else 0) - -(T (idx _ _))
        simp only [idx, I₀, List.head?_cons, List.tail_cons, Option.some.injEq, Fin.ext_iff]
        split_ifs <;> ring
      rw [hM, Matrix.charpoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1; ext i j
      by_cases h : i = j <;> simp [Matrix.charmatrix, Matrix.scalar_apply, h]
    have hne : (-sub T).charpoly ≠ 0 := (Matrix.charpoly_monic (-sub T)).ne_zero
    have hfreq : ∀ᶠ N : ℕ in Filter.atTop,
        T + ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) • I₀ ∈ {T | (sub T).det ≠ 0} := by
      have hS :
          {N : ℕ | (-sub T).charpoly.eval ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 0}.Finite := by
        refine (((-sub T).charpoly.roots.toFinset.finite_toSet).preimage fun a _ b _ h => ?_).subset
          fun N hN => by simpa [Polynomial.mem_roots hne] using hN
        have h1 : (a : ℂ) + 1 = (b : ℂ) + 1 := inv_injective (by simpa using h)
        have h2 : (a : ℂ) = b := by linear_combination h1
        exact_mod_cast h2
      rw [← Nat.cofinite_eq_atTop]
      have hco : ∀ᶠ N : ℕ in Filter.cofinite,
          (-sub T).charpoly.eval ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 :=
        Filter.eventually_cofinite.mpr (by simpa using hS)
      filter_upwards [hco] with N hN
      simpa [hdet] using hN
    have htend : Filter.Tendsto (fun N : ℕ => T + ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) • I₀)
        Filter.atTop (nhds T) := by
      have h0 : Filter.Tendsto (fun N : ℕ => ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ))
          Filter.atTop (nhds 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
          (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      refine tendsto_pi_nhds.mpr fun t => ?_
      change Filter.Tendsto (fun N : ℕ => T t + ((((N : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I₀ t)
        Filter.atTop (nhds (T t))
      simpa using tendsto_const_nhds.add (h0.mul tendsto_const_nhds)
    exact mem_closure_of_tendsto htend hfreq
  · have hspec : Holor.CPRankMax T.cprank T :=
      Nat.find_spec (p := fun r => Holor.CPRankMax r T)
        ⟨[m, n].prod, Holor.cprankMax_upper_bound T⟩
    have hfull : (sub T).rank = k := by
      simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hT
    exact le_antisymm (hle T) (hfull.symm.trans_le (hge hspec))






/-- At the boundary $m_3 = (m_1-1)(m_2-1)$, the dimension-count ceiling is $m_3+1$.
This is the arithmetic identity in [Fri12, (5.11)]. -/
theorem critical_ceilDiv {m₁ m₂ : ℕ} (h₁ : 3 ≤ m₁) (h₂ : 3 ≤ m₂) :
    m₁ * m₂ * ((m₁ - 1) * (m₂ - 1)) ⌈/⌉
      (m₁ + m₂ + (m₁ - 1) * (m₂ - 1) - 2) = (m₁ - 1) * (m₂ - 1) + 1 := by
  set b := (m₁ - 1) * (m₂ - 1)
  set d := m₁ + m₂ + b - 2
  have hb : 0 < b := Nat.mul_pos (by omega) (by omega)
  have hbd : b < d := by omega
  have hd : d + 1 = m₁ * m₂ := by
    have hdadd : d + 2 = m₁ + m₂ + b := by omega
    have hsub₁ : m₁ - 1 + 1 = m₁ := by omega
    have hsub₂ : m₂ - 1 + 1 = m₂ := by omega
    have hmul : b + m₁ + m₂ = m₁ * m₂ + 1 := by
      dsimp [b]
      rw [← hsub₁, ← hsub₂]
      simp only [Nat.add_sub_cancel]
      ring
    omega
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul (by omega : 0 < d)).2
    nlinarith
  · have hle := le_smul_ceilDiv (by omega : 0 < d) (b := m₁ * m₂ * b)
    change m₁ * m₂ * b ≤ d * (m₁ * m₂ * b ⌈/⌉ d) at hle
    by_contra h
    have : m₁ * m₂ * b ⌈/⌉ d ≤ b := by omega
    nlinarith

end Arxiv.«0805.3777»
