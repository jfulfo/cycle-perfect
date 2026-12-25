# The recordings

Everything that you need to replay the games, except your own copies of them. None of these files contains bytes of a game. The headers of the MAME recordings (`.inp`) contain the
date and time of the recording.

To compare the hashes: `awk '$1 == "|" && $6 ~ /^[0-9a-f]+$/ && length($6) == 64 {print $6 "  " $2}' FILES.md | sha256sum -c -`

## Pac-Man

Recordings for MAME 0.289 (`.inp`) and inputs as plain files (`.inputs`, two bytes for each frame; `.gz`: compressed with gzip).

| file | bytes | SHA-256 | what |
|---|---:|---|---|
| pac-man/recordings/pacman-one-coin-3337960.inputs.gz | 19050 | 348889e532d0075a2f0d8cfbf60a54309e05366fca6999add0c94bd85c6e1bc8 | plain inputs, one coin, 3,337,960 points |
| pac-man/recordings/pacman-one-coin-3337960.inp | 8628100 | 25e27174f89d09b8e359561e9476b63a89244be5bbda5e560ff9df388cfc8353 | recording by MAME of the same game |
| pac-man/recordings/pacman-one-coin-control-3328160.inputs.gz | 19050 | 75ad5b8b3dc9ea8977b2d52310c421996665cfde190ba31e09aecd246ef3a49d | its control |
| pac-man/recordings/pacman-one-coin-3335360.inputs.gz | 19231 | afbc1faf2029b72be0cf6c869441c6de648c606f68b177cd6cd9e21468712618 | plain inputs, the second game on one coin |
| pac-man/recordings/pacman-one-coin-short.inputs.gz | 2538 | e9cb503074fdeeda1605b10e084366f5557315927a4a39d0e6ea6b77730679d0 | the second game up to its wrong addition |
| pac-man/recordings/pacman-one-coin-control-3325560.inputs.gz | 19231 | 690872611a2bdc958b7ebbbc3a182b46fc85c9ab5c3b2ca75cd106b14d2d62f1 | its control |
| pac-man/recordings/pacman-one-coin-perfect-3333360.inputs.gz | 18664 | deefa12c40df153bd6fe3aa7dbe248b66dc6d2ab22b4b7309da28dc608bd464c | the perfect game |
| pac-man/recordings/pacman-3340670.inp | 8665616 | c31ac124a29cc60422f439df52085384e2448c6cfe262ad8f10ed7bae74d1146 | recording |
| pac-man/recordings/pacman-3340670.inputs | 2089514 | 9b39b9db0c1323aed67ec5af1edafbcea0e11666a193f6cf5ecca2fb9aae698f | plain inputs |
| pac-man/recordings/pacman-3350500.inp | 8639857 | 15aa2cd644aa530bd9010d0a6b20470d77c775de3ba82807d9f49ecdac7f5ccd | recording |
| pac-man/recordings/pacman-3350500.inputs | 2090366 | 29866933f92a5fbc805fb94046c9b60585c4e56109da5a134addef8dcf44258c | plain inputs |
| pac-man/recordings/pacman-minus-10000.inp | 300688 | 9b8064ed936e8361cdb592a861bd1e6631f5941d9469f8270670000f72101547 | recording |
| pac-man/recordings/pacman-minus-10000.inputs | 72350 | 0aba97203bc41d7ed0926709b0fe9fb8c99888fd9fec729bd804a637f2db1c40 | plain inputs |
| pac-man/recordings/pacman-plus-9800.inp | 322692 | 8c93ecc6ada2fd94c0bcbf7274e7c67230900efffb537e9db3e7cb87c785ae97 | recording |
| pac-man/recordings/pacman-plus-9800.inputs | 77510 | ecfda269fe50cc55ee86d286bb7eca61321a8bf175b049ac4a43f1d98f2566ab | plain inputs |
| pac-man/score-jump.gif | 667659 | 99fed8d64efd34251e2e268a087e5d45a78c67584187274a355f585b8458a1fa | a short clip, not needed for a replay: the game with 3,337,960 points, frames 89,790 to 90,130, by MAME's snapshot function, with captions; it stops for a moment before and after the jump |
