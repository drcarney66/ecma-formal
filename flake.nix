{
  description = "ecma-formal: ECMA-262 formalized in Lean, steppable in its spec-step debugger";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  # Two dev shells:
  #   default  Lean (lean, lake, leanc), Python, ruff, node, git: native + wasm builds, generators, site script
  #   wasm     default, plus headless `chrome` and `firefox` for the debugger's browser tests
  # Make a profile of each once, and again after this file changes:
  #   nix develop --profile ~/.local/state/ecma-formal/devshell -c true
  #   nix develop .#wasm --profile ~/.local/state/ecma-formal/devshell-wasm -c true
  outputs =
    { self, nixpkgs }:
    let
      # Toolchain pins: evaluation fails if the locked nixpkgs provides another Lean.
      versions = {
        lean = "4.35.0";
      };
      systems = [
        "aarch64-darwin"
        "aarch64-linux"
        "x86_64-linux"
      ];
      checkPin =
        name: want: drv:
        if drv.version == want then
          drv
        else
          throw "${name} pin drifted: flake.nix wants ${want}, locked nixpkgs provides ${drv.version}";

      perSystem =
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          lib = pkgs.lib;
          leanPackages = pkgs.leanPackages;
          lean = checkPin "lean" versions.lean leanPackages.lean4; # lean, lake, leanc
          python = pkgs.python3;
          node =
            if lib.versionAtLeast pkgs.nodejs.version "22" then
              pkgs.nodejs
            else
              throw "node ${pkgs.nodejs.version} is too old: the locked nixpkgs must provide node 22 or later";

          # The Unicode Character Database of Unicode 17.0.0: the files the Unicode tables
          # (lean/Unicode) are generated from (scripts/unicode_data.py, unicode_properties.py).
          ucd =
            let
              files = {
                "UCD.zip" = {
                  url = "https://www.unicode.org/Public/17.0.0/ucd/UCD.zip";
                  sha256 = "2066d1909b2ea93916ce092da1c0ee4808ea3ef8407c94b4f14f5b7eb263d28e";
                };
                "emoji-sequences.txt" = {
                  url = "https://www.unicode.org/Public/17.0.0/emoji/emoji-sequences.txt";
                  sha256 = "12cc8267dc33cbd11ed32bcf6fc5dc2ad9c7a77bae1bdfba2f41b1b9b3ead8dd";
                };
                "emoji-zwj-sequences.txt" = {
                  url = "https://www.unicode.org/Public/17.0.0/emoji/emoji-zwj-sequences.txt";
                  sha256 = "5b25441daed2322b068c5e70cda522946a4f0274df864445a1965a92e5fc5cad";
                };
              };
            in
            pkgs.linkFarm "ucd-17.0.0" (
              lib.mapAttrsToList (name: f: {
                inherit name;
                path = pkgs.fetchurl f;
              }) files
            );

          # The browsers of the debugger's browser tests (scripts/dbg_browser_test.py), in the wasm shell:
          # `chrome` and `firefox`, each a script that runs the app's own executable (a link would not do:
          # the apps find their frameworks beside it). Darwin: the prebuilt downloads, the only unfree
          # packages allowed; Linux: chromium (its shared memory kept out of /dev/shm) and firefox, with a
          # font (Chrome aborts on a font fallback where a headless host has none).
          unfree = import nixpkgs {
            inherit system;
            config.allowUnfreePredicate =
              pkg:
              builtins.elem (lib.getName pkg) [
                "google-chrome"
                "firefox-bin-unwrapped"
              ];
          };
          browserFonts = pkgs.makeFontsConf { fontDirectories = [ pkgs.dejavu_fonts ]; };
          browser =
            name: exe: flags:
            pkgs.writeShellScriptBin name (
              lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
                export FONTCONFIG_FILE="${browserFonts}"
              ''
              + ''
                exec "${exe}"${lib.concatMapStrings (f: " " + f) flags} "$@"
              ''
            );
          browsers =
            if pkgs.stdenv.hostPlatform.isDarwin then
              [
                (browser "chrome" "${unfree.google-chrome}/Applications/Google Chrome.app/Contents/MacOS/Google Chrome" [ ])
                (browser "firefox" "${unfree.firefox-bin-unwrapped}/Applications/Firefox.app/Contents/MacOS/firefox" [ ])
              ]
            else
              [
                (browser "chrome" "${pkgs.chromium}/bin/chromium" [ "--disable-dev-shm-usage" ])
                (browser "firefox" "${pkgs.firefox}/bin/firefox" [ ])
              ];

          common = [
            lean
            python
            pkgs.ruff
            node
            pkgs.git
          ];
        in
        {
          packages = { inherit ucd; };
          devShells.default = pkgs.mkShell {
            packages = common;
            UNICODE_UCD = "${ucd}";
          };
          devShells.wasm = pkgs.mkShell {
            packages = common ++ browsers;
            UNICODE_UCD = "${ucd}";
          };
        };
      all = nixpkgs.lib.genAttrs systems perSystem;
    in
    {
      packages = nixpkgs.lib.mapAttrs (_: s: s.packages) all;
      devShells = nixpkgs.lib.mapAttrs (_: s: s.devShells) all;
    };
}
