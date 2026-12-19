# mathspages

Maths notes in Markdown, published at <https://xavierdpt.github.io/mathspages/>.

## Adding a page

Create a `.md` file in `docs/` (use folders to group pages) and push to `main`.
The menu updates itself and the site is republished automatically.

Formulas use `$...$` inline and `$$...$$` for display. See
[docs/writing-maths.md](docs/writing-maths.md) for examples.

## Facts used without proof

A page never says "we take this for granted" or "proved on a previous page".
Every fact it uses without proving it lives in a page of `docs/foundations/`,
either proved there or listed in an "Admitted" box, and the page links to it:

```markdown
**Difference of two squares.** ([Proof](foundations/algebra.md#difference-of-squares).)
```

Headings in foundation pages carry an explicit id, such as
`## Difference of two squares {#difference-of-squares}`, so links survive a
change of wording. When a new page needs a fact that is not there yet, add it
to the right foundation page (or create one) rather than proving it inline.

## Previewing locally

```sh
python3 -m venv .venv
.venv/bin/pip install -r requirements.txt
.venv/bin/zensical serve
```

Then open <http://127.0.0.1:8000/mathspages/>.
