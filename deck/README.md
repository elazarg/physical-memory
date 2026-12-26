# The slides

**[Programs in space](https://claude.ai/artifact/8VLbQqpUs8w9M3rwJ4Z7Ra)** explains the project to a
reader who knows programming languages and has basic undergraduate physics. It is the best first
overview for a person. This folder is its source. The published page is a **public** Claude artifact made of
the three files `index.html`, `deck.js` and `style.css`. To read it locally open `index.html` in a browser.

The [explainer](../explainer/index.html) is an earlier, shorter introduction. The slides have replaced it as
the place where new results are explained.

## What is where

`node deck/check.mjs --list` prints the number, id and title of every slide.

| Part | Contents |
|---|---|
| Programs, Memory models | what a program is here, what can be observed, how the usual memory models fit in |
| Distances, Dimension, Curvature, Motion | short programs that test one property of the space, each with a figure to play with |
| Limits | what finite programs can and cannot see: events, horizons, tides, closed universes |
| Summary | the theory on one page, known against new, earlier work, how far to trust it |
| Reference | table of the shortest tests, further results, words |

In `index.html` each slide is a `<section>` with an id. In `deck.js` the function of the same name in `init` draws
its figure when the slide is first shown. Text shrinks from 20 to 15 px to fit the window. Colors are variables in
`style.css`, with one set for each theme in the Aa menu.

## Changing a slide

1. Take the claim from the [notes](../notes/README.md), with its hypotheses, not from another slide.
2. Edit the files. Refer to a slide by id, `<a class="to" href="#tides">slide</a>`. The number is filled in.
3. If the result matters for the whole, also update the slides `whole`, `summary` and `morespace` or its neighbors.
4. Run `node deck/check.mjs`. It takes about 20 seconds and needs Node 22 and Chromium (set `CHROME`, or install Playwright's
   headless shell). It opens every slide at five window sizes and in two themes, moves the sliders, and reports errors,
   overflow, clipped labels, wrapped footers and wrong links.
5. Look at the result: `node deck/check.mjs --shot tides --skin night --size 1280x640 --out tides.png`.
6. Commit, then publish.

## How the slides are written

- Plain and direct. They explain, they do not promote: no selling, no big numbers for effect, no ratings, no
  teasing questions. Describe the object first, then what it shows.
- Short sentences and everyday words. Say "a universe at rest", not "an ultrastatic product".
- A program is a list of `x ← 1` (write) and `x → 1` (read).
- The footer has one line each for **Known**, **Added here** and **How surprising?** Known results get a name and a
  year. "Added here" claims only that searches found nothing earlier.
- A new result is never listed under "also". Results without a slide go to the Reference slides on more results.
- State what nobody has refereed. Correct a slide as soon as a note corrects a claim.

## Publishing

Only a Claude session signed in as the owner can publish. Use the `claude-artifacts` tools. Others can
edit and check the files here and leave publishing for later.

- Artifact id `3ca4def8-50d5-4821-a1bb-4729df5e2e39`, title "Programs in space", shared with everyone who has the link.
- Read the live version with `get_artifact` first. `list_files` gives the SHA-256 of each live file. They should equal those of the
  last published commit (`git show COMMIT:deck/index.html | sha256sum`). If not, someone published from elsewhere. Read the live
  files and keep those changes.
- Call `publish_files` with that version as `base_version`, `shared_live` set to `public`, `artifact_title` set to the title,
  a short label, and the three files under the names above. Do not publish this README or the check script.
- Everyone can read the page. Keep names, account details, machine paths and private links out of it.
