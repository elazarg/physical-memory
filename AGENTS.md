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
- Paper.lean is the future statement audit. Wait for the paper scope before
  choosing a library or pinning a toolchain. Keep implementation proofs in
  separate modules once formalization begins.
- Keep explainer/ limited to trusted static browser assets. Keep private
  conversations, machine paths and local logs out of tracked files.
- If a local history index exists at `.git/assistant-history/README.md`, it
  points to private conversations from before the split. Use it for context
  when requested. Verify claims against the current notes.
