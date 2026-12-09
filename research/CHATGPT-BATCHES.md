# ChatGPT batch intake — explicit-formula core (3CORE-2)

Burner 3CORE-2, Dec 9, 2026. Tracker for the ChatGPT lemma batches that
feed this core. ChatGPT is the Cook (statements + proof sketches); Muse is
the Formalizer (Lean, compiler, CI). The batch prompt lives at
`~/workspace/erdos-cook/chatgpt-core-batch1-prompt.md` — read it before
recording any batch; the tracker matches its format.

## The rule that governs everything

**A ChatGPT sketch is NEVER treated as proved until Lean certifies it:
exit 0 with standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`), no `sorry`, no `admit`, no custom axioms.** A batch entry
marked `proposed` means "a sketch exists". Only Lean moves it to `proved`.
If Lean rejects a lemma, that is signal, not failure: record the error
verbatim, repair (restate, split, replace), never defend the sketch.

## Intake protocol

1. **Arrival.** A batch arrives from the parent (pasted ChatGPT reply).
   Do NOT go fetch it; do NOT invent it. Record the arrival date, the
   batch number, and the scope exactly as returned.
2. **Recording.** Open one GitHub issue per batch using
   `.github/ISSUE_TEMPLATE/batch.md` ("[Batch N] <scope>", label `batch`).
   One issue = ~10 lemmas = one coherent assembly, assembly last. Copy
   each lemma verbatim into the issue in the batch format (Statement /
   Proof sketch / Mathlib premises / Depends on / Parallelizable / Risk /
   Novelty). Do not silently weaken a hypothesis or drop a quantifier;
   statement match with `Spec.lean` is sacred.
3. **Tracking.** Add a `BATCH-N` section below, one row per lemma, with
   the per-lemma status. Update the row when Lean speaks, never before.
4. **Formalization.** Muse formalizes in dependency order; independent
   lemmas may go in parallel. A lemma that is proved moves to a proved
   file (`Basic` / `Chebyshev` / `Continuity` / a new proved file) and
   its `sorry` disappears; update `formalization.yaml` (sorry_count,
   alignment) and `comparator.json` (theorem_names) in the same change.
5. **Failure.** A lemma that Lean rejects goes to `failed-repair` with
   the Lean error verbatim, then back to ChatGPT for repair. A lemma
   abandoned after repair attempts goes to `dropped-with-reason` with the
   reason stated; it is never silently deleted from the record.

## Per-lemma status fields

| Status | Meaning |
|---|---|
| `proposed` | Sketch received from ChatGPT; not yet attempted in Lean. |
| `formalizing` | In Lean now (branch / file noted). |
| `proved` | Lean exit 0, standard axioms only, 0 sorry. The ONLY status that counts as done. |
| `failed-repair` | Lean rejected it; Lean error recorded verbatim; awaiting a repaired statement/sketch. |
| `dropped-with-reason` | Abandoned; reason recorded (e.g. false as stated, subsumed by another lemma, unprovable with available premises). |

## BATCH-1 — smoothed Perron (P1 + P3 + assembly) — AWAITING

- **Scope (per `chatgpt-core-batch1-prompt.md`):** ~10 lemmas covering
  P1 (Mellin transform of the smoothed sum, incl. the one interchange
  computation `∫_{t=n}^∞ (1 - n/t) * t^(s-1) dt = n^s / (s * (s+1))`),
  P3 (`VerticalIntegrable` on `Re s = 2`), and the assembly
  (`smoothedPerron` via `mellinInv_mellin_eq` at `σ = 2`). P2
  (`chebPsi_norm_le`, `chebPsiSmooth_norm_le`) and P4
  (`continuous_chebPsiSmooth`) are already proved — listed as premises,
  not re-derived. No residue theorem, no contour shifting, no GRH, no
  zero counting in this batch. Target theorem: `smoothedPerron` in
  `Spec.lean`.
- **Status: AWAITING — no batch has arrived yet (Dec 9, 2026).** No lemmas
  are recorded below, and none are invented: the rows will be filled in
  verbatim when the batch arrives from the parent.
- **Issue:** not yet opened (opens on arrival, per the protocol above).

| Lemma | Statement (Lean) | Depends on | Parallelizable | Status | Lean evidence |
|---|---|---|---|---|---|
| _none yet_ | — | — | — | — | — |

## BATCH-2 — zero counting (planned, DO NOT START)

Zero counting `N(T, χ) ≪ T log (qT)` via Jensen (`sum_divisor_le` on
`completedLFunction χ`, circle bound on `log|completedLFunction|`).
Starts only after Batch 1 is green. No entry is recorded until it is
requested.
