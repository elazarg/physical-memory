# Working on physical memory

- Start with README.md and papers/README.md. Check the hypotheses in the linked
  research notes before importing a claim into a manuscript. Earlier notes
  sometimes ask questions answered by later ones.
- Keep research notes in notes/ and their executable evidence in checks/.
  Use ./check.sh --list to find check names. Run affected checks after edits.
  Some scripts read tables and programs directly from Markdown.
- Distinguish read values, final values and full landing orders. State whether
  positions are fixed or freely chosen, whether signals always arrive, and
  which parts may move. Label finite evidence and open questions explicitly.
- overleaf/ belongs to its own Git repository. Keep manuscript edits and
  commits there. Never stage that directory or rely on it for research checks.
- Paper.lean and PaperGeometry.lean are the statement audits, in print order under manuscript labels. Proofs
  belong in PhysicalMemory/. Run `lake build` after Lean edits; Audit.lean fails it on a
  `sorry` or an extra axiom. Update the coverage table in papers/LEAN.md with each new
  statement. Code copied from elsewhere keeps its licence notice and source.
- Statements.lean and Proofs.lean in FiniteCausalOrders/ must contain the same definitions and statements. After edits run
  `lake comparator --config comparator.json`. Start every new Lean file with `module`.
- upstream/ has the theorem on order isomorphisms for the library pseudo-riemannian. It is not part of
  `lake build`. Run `./upstream/check.sh` after edits to it or to the files that the script copies.
- deck/ is the source of the published slides, the current overview for people.
  Read deck/README.md before editing or publishing them. When a note adds or
  corrects a main result, update the slides that state it and run
  `node deck/check.mjs`.
- Keep explainer/ and deck/ limited to trusted static browser assets. Keep private
  conversations, machine paths and local logs out of tracked files.
- If a local history index exists at `.git/assistant-history/README.md`, it
  points to private conversations from before the split. Use it for context
  when requested. Verify claims against the current notes.
